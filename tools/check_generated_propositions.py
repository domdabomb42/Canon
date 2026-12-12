"""Check actual generated theorem statements and fixture propositions with an independent evaluator.
This checks the finite statements, not their Lean proof terms or legality.
"""
from pathlib import Path
import itertools,json,re,collections
from verify_rule_translation import Parser,evaluate
ROOT=Path(__file__).resolve().parents[1]

def convert(v):
    if v in ('true','false'):return v=='true'
    if v.isdigit():return int(v)
    raise ValueError(v)
def main():
    index=json.loads((ROOT/'review/semantic-index.json').read_text(encoding='utf-8'));models={};count=collections.Counter()
    for r in index:
        s=(ROOT/r['lean_file']).read_text(encoding='utf-8');ns=r['lean_file'].removesuffix('.lean').replace('/','.')
        for q in r['rules']:
            m=re.search(r'^def '+re.escape(q['name'])+r' (.*?) : Bool :=\n  ([^\n]+)$',s,re.M);assert m
            models[ns+'.'+q['name']]=(q['args'],Parser(m[2]).parse())
        for theorem in r['theorems']:
            m=re.search(r'^theorem '+re.escape(theorem)+r' (.*?):\s*\n\s*(\w+) (.*?) = (true|false) := by\n\s*(.*?)\n',s,re.M);assert m,(r['canon'],theorem)
            params=re.findall(r'\((\w+) : Bool\)',m[1]);args,tree=models[ns+'.'+m[2]];terms=m[3].split(); assert len(args)==len(terms)
            assert len(params)==len(set(params))
            expected=convert(m[4]); assert m[5].endswith('decide')
            for values in itertools.product([False,True],repeat=len(params)):
                e=dict(zip(params,values)); actual={a:(e[t] if t in e else convert(t)) for (a,typ),t in zip(args,terms)}
                assert evaluate(tree,actual)==expected,(ns,theorem,e)
                count['universal_boolean_instances_checked']+=1
            count['named_generated_statements_checked']+=1
    for file in ['canon_rule_cases.lean','mutation_witnesses.lean']:
        for line in (ROOT/'tests/fixtures'/file).read_text(encoding='utf-8').splitlines():
            if not line.startswith('example'):continue
            m=re.fullmatch(r'example : ([\w.]+) (.*?) = (true|false) := by decide',line);assert m,line
            args,t=models[m[1]];vals=m[2].split();assert len(vals)==len(args)
            e={a:convert(v) for (a,typ),v in zip(args,vals)}
            assert evaluate(t,e)==convert(m[3]),line
            count['actual_fixture_statements_checked']+=1
    print(json.dumps(dict(count),indent=2));(ROOT/'review/generated-proposition-checks.json').write_text(json.dumps({**count,'status':'Finite statement evaluation, not kernel verification'},indent=2)+'\n')
if __name__=='__main__':main()
