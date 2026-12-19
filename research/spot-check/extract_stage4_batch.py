"""Print source-first notes and frozen Lean declarations for one sample batch."""
from __future__ import annotations
import argparse, json, re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
AUDIT=Path(__file__).resolve().parent
MANIFEST=AUDIT/'sample-manifest.json'
SOURCE=AUDIT/'source-first-stage4.json'
IMPL=AUDIT/'snapshots'/'implementations'

def module_path(name: str) -> str:
    return name if name.endswith('.lean') else name.replace('.', '/')+'.lean'

def declaration(lines: list[str], name: str):
    leaf=name.split('.')[-1]
    head=re.compile(r'^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|opaque|axiom|class|instance)\s+'+re.escape(leaf)+r'\b')
    starts=[i for i,line in enumerate(lines) if head.search(line)]
    if not starts:return None
    start=starts[0]
    next_head=re.compile(r'^(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|opaque|axiom|class|instance)\s+')
    end=len(lines)
    for i in range(start+1,len(lines)):
        if next_head.search(lines[i]):end=i;break
    end=min(end,start+38)
    return start+1,lines[start:end]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--category',choices=['random','high_risk','recently_completed'],required=True);ap.add_argument('--start',type=int,default=1);ap.add_argument('--count',type=int,default=25)
    a=ap.parse_args()
    m=json.loads(MANIFEST.read_text(encoding='utf-8'));s=json.loads(SOURCE.read_text(encoding='utf-8'))
    rows=m['stage4'][a.category] if a.category!='recently_completed' else m['stage4'][a.category]['selected']
    source={r['audit_id']:r for r in s['items']}
    for offset,r in enumerate(rows[a.start-1:a.start-1+a.count],a.start):
        sr=source.get(r['audit_id'],{});note=sr.get('source_first_assessment') or {}
        print(f"\n## {offset}. {r['audit_id']} | B{r['book']} c.{r['canon']} {r['clause']} | {r.get('version_track')}")
        print('SOURCE requirements:', ' ; '.join(note.get('substantive_requirements') or []))
        print('EXPECTED:', ' ; '.join(note.get('expected_logical_consequences') or []))
        print('COUNTEREXAMPLE:',note.get('counterexample_or_boundary_case'))
        mod=r.get('lean_module')
        if not mod:print('LEAN: no module ref');continue
        rel=module_path(mod);path=IMPL/rel
        if not path.exists():print('LEAN: missing frozen module',rel);continue
        lines=path.read_text(encoding='utf-8').splitlines()
        names=r.get('substantive_theorem_declarations') or r.get('proved_theorem_declarations') or r.get('lean_declarations') or []
        # Keep the clause model plus at most two theorem declarations.
        names=(r.get('lean_declarations') or [])[:1]+[n for n in names if n not in (r.get('lean_declarations') or [])[:1]][:2]
        seen=set()
        print('LEAN module:',rel)
        for nm in names:
            leaf=nm.split('.')[-1]
            if leaf in seen:continue
            seen.add(leaf);found=declaration(lines,nm)
            if found:
                ln,body=found;print(f'--- {leaf} L{ln} ---');print('\n'.join(f'{ln+i}: {line}' for i,line in enumerate(body)))
            else:
                print(f'--- {leaf}: declaration start not found in module ---')

if __name__=='__main__':main()
