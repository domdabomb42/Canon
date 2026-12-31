"""Compile and inspect elaborated project declarations' axiom dependencies."""
from __future__ import annotations
import json
import re
import subprocess
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
RESULTS=ROOT/'results'
ALLOWED_FOUNDATIONAL_AXIOMS={'propext', 'Quot.sound'}
# Lean permits declaration names to be explicitly qualified, including a
# namespace prefix that differs from the surrounding `namespace` block.
# Keep every segment so the generated `#print axioms` command addresses the
# declaration that was actually inspected.
DECL=re.compile(r'^\s*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|opaque|structure|inductive)\s+([\w\'!?]+(?:\.[\w\'!?]+)*)',re.M)
FORBIDDEN=re.compile(r'\b(?:sorry|admit|axiom)\b')

def code_without_comments_or_strings(source:str)->str:
    """Preserve line positions while masking Lean comments and quoted strings."""
    out=[];i=0;depth=0;line_comment=False;quoted=False
    while i<len(source):
        ch=source[i];nxt=source[i:i+2]
        if ch=='\n':line_comment=False
        if line_comment:
            out.append('\n' if ch=='\n' else ' ');i+=1;continue
        if depth:
            if nxt=='/-':depth+=1;out.extend('  ');i+=2;continue
            if nxt=='-/':depth-=1;out.extend('  ');i+=2;continue
            out.append('\n' if ch=='\n' else ' ');i+=1;continue
        if quoted:
            if ch=='\\' and i+1<len(source):out.extend('  ');i+=2;continue
            if ch=='"':quoted=False
            out.append('\n' if ch=='\n' else ' ');i+=1;continue
        if nxt=='--':line_comment=True;out.extend('  ');i+=2;continue
        if nxt=='/-':depth=1;out.extend('  ');i+=2;continue
        if ch=='"':quoted=True;out.append(' ');i+=1;continue
        out.append(ch);i+=1
    return ''.join(out)

def inspect_source(source:str)->list[dict]:
    clean=code_without_comments_or_strings(source)
    return [{'line':clean.count('\n',0,m.start())+1,'token':m.group(0)} for m in FORBIDDEN.finditer(clean)]

def declarations(files:list[Path])->tuple[list[dict],list[dict]]:
    found=[];violations=[]
    for path in files:
        text=path.read_text(encoding='utf-8')
        relative=path.relative_to(ROOT).as_posix()
        violations.extend({'file':relative,**v} for v in inspect_source(text))
        namespace=''
        scopes=[]
        for line_number,line in enumerate(code_without_comments_or_strings(text).splitlines(),1):
            m=re.match(r'\s*namespace\s+([\w.]+)',line)
            if m:
                scopes.append(('namespace',namespace))
                namespace=(namespace+'.' if namespace else '')+m[1]
            elif re.match(r'\s*section(?:\s+[\w.]+)?\s*$',line):
                scopes.append(('section',namespace))
            elif re.match(r'\s*end(?:\s+[\w.]+)?\s*$',line) and scopes:
                _,namespace=scopes.pop()
            m=DECL.match(line)
            if m and not re.match(r'\s*private\s+',line):
                found.append({'name':namespace+'.'+m[2] if namespace else m[2],
                              'kind':m[1],'file':relative,'line':line_number})
    return found,violations

def run()->dict:
    # Imported .olean files must be rebuilt from the sources being inventoried.
    # Inspecting an old successful build can miss a newly introduced dependency.
    build=subprocess.run(['lake','build'],cwd=ROOT,capture_output=True,text=True,encoding='utf-8',errors='replace')
    if build.returncode:
        raise RuntimeError('Lean build failed before dependency inspection:\n'+build.stdout+build.stderr)
    files=sorted((ROOT/'CanonLaw').rglob('*.lean'))+[ROOT/'CanonLaw.lean']
    decls,violations=declarations(files)
    inspection=RESULTS/'ProofInspect.lean'
    inspection.write_text('import CanonLaw\n\n'+'\n'.join('#print axioms '+d['name'] for d in decls)+'\n',encoding='utf-8')
    command=['lake','env','lean',str(inspection.relative_to(ROOT))]
    process=subprocess.run(command,cwd=ROOT,capture_output=True,text=True,encoding='utf-8',errors='replace')
    axiom_lines={}
    pattern=re.compile(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",re.M)
    for m in pattern.finditer(process.stdout):
        axiom_lines[m[1]]=[] if m[2] is None else [x.strip() for x in m[2].split(',') if x.strip()]
    for d in decls:
        d['axiom_dependencies']=axiom_lines.get(d['name'])
        if d['axiom_dependencies'] is None:
            violations.append({'file':d['file'],'line':d['line'],'token':'axiom_inspection_missing'})
        for name in d['axiom_dependencies'] or []:
            if name not in ALLOWED_FOUNDATIONAL_AXIOMS:
                violations.append({'file':d['file'],'line':d['line'],'token':'unapproved_axiom_dependency:'+name})
    if process.returncode:
        violations.append({'file':'results/ProofInspect.lean','line':0,'token':'lean_inspection_failed'})
    result={'method':'Lean #print axioms on elaborated declarations plus complete source token gate',
            'allowed_foundational_axioms':sorted(ALLOWED_FOUNDATIONAL_AXIOMS),
            'declaration_count':len(decls),'theorem_count':sum(d['kind'] in {'theorem','lemma'} for d in decls),
            'declarations':decls,'violations':violations,'lean_exit_code':process.returncode,
            'lean_output':process.stdout+process.stderr}
    (RESULTS/'proof_dependencies.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'declarations':len(decls),'theorems':result['theorem_count'],
                      'violations':len(violations),'lean_exit_code':process.returncode}))
    return result

if __name__=='__main__':
    result=run()
    if result['violations']:raise SystemExit(1)
