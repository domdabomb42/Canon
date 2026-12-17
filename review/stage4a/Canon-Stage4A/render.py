"""Render reviewed direct IR as *propositions*, not proofs or legal axioms.
Writes an isolated staging file; never import into production automatically.
The receipt is a local structural check, not a trusted review signature.
"""
import argparse,re
from pathlib import Path
from stage4a import load,check,sha_file
NAME=re.compile(r'[A-Za-z_][A-Za-z0-9_]*\Z')
def q(s):
    check(isinstance(s,str) and NAME.fullmatch(s),f'unsafe Lean identifier {s!r}')
    return '«'+s+'»'
def qualified(s):return '.'.join(q(p) for p in s.split('.'))
def render_record(r,registry):
    syms={s['id']:s for s in registry['symbols']};sorts=registry['lean_sorts']
    def app(name,args):return '('+' '.join([qualified(syms[name]['lean_name']),*map(term,args)])+')'
    def term(t):
        if t['kind']=='var':return q(t['name'])
        if t['kind']=='nat':return str(t['value'])
        return app(t['symbol'],t['args'])
    def expr(x):
        op=x['op']
        if op=='atom':return app(x['symbol'],x['args'])
        if op in ('and','or'):return '('+(' ∧ ' if op=='and' else ' ∨ ').join(map(expr,x['args']))+')'
        if op=='not':return '(¬ '+expr(x['arg'])+')'
        if op in ('implies','iff'):return '('+expr(x['left'])+(' → ' if op=='implies' else ' ↔ ')+expr(x['right'])+')'
        if op=='compare':return '('+term(x['left'])+' '+{'lt':'<','le':'≤','eq':'=','ge':'≥','gt':'>'}[x['relation']]+' '+term(x['right'])+')'
        if op in ('forall','exists'):
            b=x['binder'];return '('+('∀ ' if op=='forall' else '∃ ')+q(b['name'])+' : '+qualified(sorts[b['sort']])+', '+expr(x['body'])+')'
        return {'true':'True','false':'False'}[op]
    bind=' '.join('('+q(b['name'])+' : '+qualified(sorts[b['sort']])+')' for b in r['binders'])
    guard=expr(r['guard']);conclusion=expr(r['conclusion']['predicate']);d=r['conclusion']['direction']
    check(d in ('sufficient','necessary','equivalence','constitutive'),'unsupported direction')
    # A constitutive statement needs an explicit equivalence decision rather than guessing.
    check(d!='constitutive','constitutive direction requires a reviewed equivalence or sufficient direction')
    formula=guard+' → '+conclusion if d=='sufficient' else conclusion+' → '+guard if d=='necessary' else guard+' ↔ '+conclusion
    return f'def {q(r["rule_id"])} {bind} : Prop :=\n  {formula}\n'
def main():
    p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--ir',type=Path,required=True);p.add_argument('--symbols',type=Path,required=True);p.add_argument('--receipt',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    receipt=load(a.receipt);check(not receipt['errors'],'validation failed');check(receipt['ir_sha256']==sha_file(a.ir) and receipt['symbols_sha256']==sha_file(a.symbols),'receipt is stale')
    check(receipt['contract_sha256']==sha_file(a.repo/'review/stage3/stage4-entry-contract.md'),'entry contract changed')
    check(a.out.suffix=='.lean' and not a.out.exists(),'new staging .lean file only');check(not a.out.resolve().is_relative_to((a.repo/'CanonLaw').resolve()),'refusing production path')
    registry=load(a.symbols);ids=set(receipt['template_candidates_for_lean_review']);records=[r for r in load(a.ir) if r['rule_id'] in ids];check(records,'no reviewed template candidates')
    imports=[]
    for m in registry['imports']:
        check(all(NAME.fullmatch(s) for s in m.split('.')),'unsafe module name');imports.append('import '+m)
    src='\n'.join(imports)+ '\n\nnamespace CanonLaw.Stage4.Staging\n\n-- Local propositions only; not axioms or certified law.\n\n'+'\n'.join(render_record(r,registry) for r in records)+'\nend CanonLaw.Stage4.Staging\n'
    a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(src,encoding='utf-8');print(f'Rendered {len(records)} uncompiled propositions to {a.out}')
if __name__=='__main__':main()
