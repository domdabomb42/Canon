"""Fail-closed standalone verifier: no verified status without Lean and dependency checks."""
from pathlib import Path
import subprocess,sys,re,json
ROOT=Path(__file__).resolve().parents[1]
# The upstream production gate permits only propext. Reuse its convention here.
def run(args):
    r=subprocess.run(args,cwd=ROOT,capture_output=True,text=True,encoding='utf-8')
    print(r.stdout+r.stderr,end='')
    if r.returncode:raise SystemExit(r.returncode)
    return r.stdout
if __name__=='__main__':
    try:
        for tool in ['check_continuation.py','audit_provisions.py','verify_rule_translation.py','check_generated_propositions.py','audit_books_ii_vii.py','verify_books_ii_vii.py','verify_books_ii_iii.py','verify_books_ii_vi.py','verify_books_iv_vii.py','verify_iv_vii_backlog.py']:
            run([sys.executable,'tools/'+tool])
        run(['lake','build'])
        run([sys.executable,'-m','unittest','discover','-s','tests','-v'])
        names=[]
        for f in sorted((ROOT/'CanonLaw').rglob('*.lean')):
            ns=''
            for line in f.read_text().splitlines():
                m=re.match(r'namespace\s+([\w.]+)',line)
                if m:ns=m.group(1)
                m=re.match(r'(?:theorem|lemma|def|abbrev|opaque|instance)\s+([\w\'!?]+)\s*[:( ]',line)
                if m:names.append(f'{ns}.{m.group(1)}' if ns else m.group(1))
        inspect=ROOT/'review/InspectCandidates.lean';inspect.write_text('import CanonLaw\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
        out=run(['lake','env','lean',str(inspect.relative_to(ROOT))]); found={}
        for m in re.finditer(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out,re.M):
            found[m[1]]=[] if m[2] is None else [x.strip() for x in m[2].split(',') if x.strip()]
        missing=set(names)-set(found);bad={n:a for n,a in found.items() if set(a)-{'propext'}}
        if missing or bad:raise SystemExit(f'Dependency gate failed: missing={missing}, unapproved={bad}')
        print(f'Lean build, fixtures and dependency inspection passed for {len(names)} named declarations. Legal fidelity not certified.')
    except FileNotFoundError as e:raise SystemExit('Lean/Lake unavailable: '+str(e))
