"""Inventory-wide triage; a link is not a legal or proof certificate."""
import ast,csv,json,collections,argparse
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]; R=ROOT/'review'
def book(n): return next(i for i,b in enumerate([203,746,833,1253,1310,1399,1752],1) if n<=b)
def write(name,rows):
    with (R/name).open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def main():
    p=argparse.ArgumentParser();p.add_argument('--require-complete',action='store_true');a=p.parse_args()
    ledger=[x for x in json.loads((R/'provision-ledger.json').read_text(encoding='utf-8')) if x['canon']>=204]
    index=[x for x in json.loads((R/'semantic-index.json').read_text(encoding='utf-8')) if x['canon']>=204]
    links=collections.defaultdict(list); counts=collections.defaultdict(collections.Counter); provisions=[]; rules=[]
    for r in ledger:
        n=r['canon']; b=book(n); c=counts[b]; c['provisions']+=1
        status=r['source_linkage_status']; explicit=status.startswith('explicit_'); c['explicit' if explicit else 'hint' if 'automatic' in status else 'unmapped']+=1
        if explicit:
            for k in r['candidate_rules']:
                if k:links[n,k].append(r['provision'])
        provisions.append({'book':b,'canon':n,'provision':r['provision'],'status':status,'rules':';'.join(r['candidate_rules']),'review_note':r['review_note'],'priority':'source_boundary' if r['historical_parser_flag'] else 'semantic_gap' if not explicit else 'legal_completeness','latin_url':r['latin_url'],'english_url':r['english_url'],'source_version_certified':False,'all_consequences_formalized':False,'kernel_verified':False})
    for rec in index:
        n=rec['canon'];b=book(n);c=counts[b];c['canons']+=1
        for q in rec['rules']:
            node=ast.parse(q['expression'],mode='eval').body; linked=links[n,q['name']]; c['rules']+=1;c['explicit_rule_links']+=bool(linked)
            flags=[]
            if isinstance(node,ast.Name):flags.append('classified_fact_identity')
            if any(t=='Nat' for _,t in q['args']):flags.append('numeric_boundary_review')
            if any(isinstance(x,ast.UnaryOp) for x in ast.walk(node)):flags.append('negative_fact_evidence_review')
            if not linked:flags.append('no_explicit_provision_link')
            rules.append({'book':b,'canon':n,'rule':q['name'],'explicit_provisions':';'.join(linked),'triage_flags':';'.join(flags),'candidate_meaning':q['meaning'],'expression':q['expression'],'lean_file':rec['lean_file'],'source_version_certified':False,'semantic_completeness_certified':False,'kernel_verified':False})
    assert {r['canon'] for r in ledger}=={r['canon'] for r in index}==set(range(204,1753))
    for b,c in counts.items():c['canons_with_explicit_links']=len({r['canon'] for r in provisions if r['book']==b and r['status'].startswith('explicit_')})
    write('books-ii-vii-provision-triage.csv',provisions);write('books-ii-vii-rule-triage.csv',rules)
    report={'books':dict(counts),'totals':dict(sum(counts.values(),collections.Counter())),'fully_certified_provisions':0,'scope':'Exhaustive inventory triage only, not exhaustive semantic/source review.'}
    (R/'books-ii-vii-triage-summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
    if a.require_complete:raise SystemExit('Incomplete legal/source/kernel review; completion gate closed.')
if __name__=='__main__':main()
