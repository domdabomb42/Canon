"""Deterministically emit scoped Lean rules, finite proof cases and review index."""
from pathlib import Path
import ast, itertools, json, re, hashlib
from collections import defaultdict
ROOT=Path(__file__).resolve().parents[1]
RULES=ROOT/'review/rules.tsv'
LATIN='https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html'
BOOKS=[(1,203),(204,746),(747,833),(834,1253),(1254,1310),(1311,1399),(1400,1752)]
ROMAN=['I','II','III','IV','V','VI','VII']
PAGES=[[(1,6),(7,22),(23,28),(29,34),(35,93),(94,95),(96,123),(124,128),(129,144),(145,196),(197,199),(200,203)],[(204,207),(208,329),(330,367),(368,430),(431,459),(460,572),(573,606),(607,709),(710,730),(731,746)],[(747,755),(756,780),(781,792),(793,821),(822,833)],[(834,878),(879,958),(959,997),(998,1165),(1166,1190),(1191,1204),(1205,1243),(1244,1253)],[(1254,1310)],[(1311,1363),(1364,1399)],[(1400,1500),(1501,1670),(1671,1716),(1717,1731),(1732,1752)]]
def book(n): return next(i for i,(a,b) in enumerate(BOOKS,1) if a<=n<=b)
def roman(n): return ROMAN[book(n)-1]
def english(n):
    i=book(n); a,b=next((a,b) for a,b in PAGES[i-1] if a<=n<=b)
    return f'https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib{i}-cann{a}-{b}_en.html'
def latin(n): return f'https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liber{roman(n)}_la.html' 
def lean(node):
    if isinstance(node,ast.Name): return node.id
    if isinstance(node,ast.Constant): return str(node.value).lower() if isinstance(node.value,bool) else str(node.value)
    if isinstance(node,ast.BoolOp): return '('+(' && ' if isinstance(node.op,ast.And) else ' || ').join(map(lean,node.values))+')'
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.Not): return '(!'+lean(node.operand)+')'
    if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Mult): return f'({lean(node.left)} * {lean(node.right)})'
    if isinstance(node,ast.Compare) and len(node.ops)==1:
        op={ast.GtE:'≥',ast.LtE:'≤',ast.Gt:'>',ast.Lt:'<',ast.Eq:'='}[type(node.ops[0])]
        return f'(decide ({lean(node.left)} {op} {lean(node.comparators[0])}))'
    raise ValueError(ast.dump(node))
def val(x): return str(x).lower() if isinstance(x,bool) else str(x)
def bind(args): return ' '.join(f'({name} : {typ})' for name,typ in args)
def app(name, args): return name+' '+' '.join(args)
rows=defaultdict(list)
for line in RULES.read_text().splitlines():
    n,name,args,expr,meaning=line.split('|',4); n=int(n)
    args=[(x.split(':')[0], 'Nat' if x.endswith(':n') else 'Bool') for x in args.split()]
    tree=ast.parse(expr.strip(), mode='eval'); code=compile(tree,'<rule>','eval')
    assert set(x.id for x in ast.walk(tree) if isinstance(x,ast.Name))==set(x[0] for x in args),(n,name)
    rows[n].append(dict(name=name,args=args,expression=expr.strip(),lean=lean(tree.body),meaning=meaning,code=code))
assert set(rows) == set(range(5,1753)) - {108,109}
assert all(len({r["name"] for r in rules}) == len(rules) for rules in rows.values())
legacy_path=ROOT/'review/iv-vii-legacy-candidate-exclusions.json'
legacy_keys={(r['canon'],r['legacy_rule']):r for r in json.loads(legacy_path.read_text())} if legacy_path.exists() else {}
registry=[]; cases=[]; count=0; named=0; fixture=['/- Generated synthetic proof obligations; not factual claims. -/']
for n in sorted(rows): fixture.append(f'import CanonLaw.Book{roman(n)}.Canon{n}')
fixture.append('')
for n, rules in rows.items():
    ns=f'CanonLaw.Book{roman(n)}.Canon{n}'
    lines=['import Std','',f'namespace {ns}','',f'/- Canon {n}: source-scoped rule fragments, not a complete judgment procedure.',f'   Latin: {latin(n)}',f'   English: {english(n)}','   Inputs are adjudicated facts for the SAME legal object, time and context.', '   False means the named local conclusion/gate is not established by this rule;', '   it does not assert the opposite legal judgment unless the name expressly says so.', '   No factual defaults, current consolidation or global precedence are inferred. -/','']
    decls=[]; theorem_names=[]
    for rule in rules:
        name,args,expr,meaning,code=(rule[k] for k in ['name','args','lean','meaning','code'])
        if (n,name) in legacy_keys:
            rule['review_status']='legacy_partial_or_superseded'
            lines.append('-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.')
        lines += [f'/-- {meaning} -/',f'def {name} {bind(args)} : Bool :=',f'  {expr}','']
        decls.append(name)
        # Independently evaluate all Boolean inputs; use a boundary grid for Nat.
        constants=sorted({x.value for x in ast.walk(ast.parse(rule['expression'],mode='eval')) if isinstance(x,ast.Constant) and type(x.value) is int})
        nums=sorted({0,1,2,3,4,5,6,7,17,18,29,30,49,50,51,99,100,101,*[k+d for k in constants for d in [-1,0,1] if k+d>=0]})
        grid=[(False,True) if typ=='Bool' else nums for _,typ in args]
        vals=list(itertools.product(*grid)); results=[bool(eval(code,{'__builtins__':{}},dict(zip([a for a,_ in args],v)))) for v in vals]
        assert len(set(results))==2,(n,name)
        count+=len(vals)
        # A true and false case, plus boundary variations and single-bit changes.
        true=next(v for v,r in zip(vals,results) if r); false=next(v for v,r in zip(vals,results) if not r)
        selected={true,false}
        for base in [true,false]:
            for i,g in enumerate(grid):
                for value in g if args[i][1]=='Bool' else [x for x in g if x in constants or x-1 in constants or x+1 in constants]:
                    v=list(base); v[i]=value; selected.add(tuple(v))
        fixture.append(f'-- Canon {n}, {name}: explicit positive/negative and boundary cases.')
        for v in sorted(selected):
            result=bool(eval(code,{'__builtins__':{}},dict(zip([a for a,_ in args],v))))
            fixture.append(f'example : {app(ns+"."+name,[val(x) for x in v])} = {val(result)} := by decide')
            cases.append({'canon':n,'rule':name,'inputs':dict(zip([a for a,_ in args],v)),'expected':result})
        # Generate named universal lemmas only for nontrivial Boolean rules.
        # Find minimal sufficient partial assignments, then prove by cases on the remaining variables.
        if all(typ=='Bool' for _,typ in args) and len(args)>=2:
            for desired,tag in [(False,'blocked'),(True,'sufficient')]:
                choices=[]
                for k in range(1,min(3,len(args)-1)+1):
                    for ids in itertools.combinations(range(len(args)),k):
                        for bits in itertools.product([False,True],repeat=k):
                            fixed=dict(zip(ids,bits))
                            if all(r==desired for v,r in zip(vals,results) if all(v[i]==b for i,b in fixed.items())):
                                choices.append(fixed)
                    if choices: break
                if not choices: continue
                fixed=choices[-1]; free=[(a,t) for i,(a,t) in enumerate(args) if i not in fixed]
                th=f'{name}_{tag}'
                given=', '.join(f'{args[i][0]} = {val(b)}' for i,b in fixed.items())
                lines += [f'/-- Sufficient local test: fixing {given} forces the stated result,', '    regardless of the other classified inputs. -/','set_option maxHeartbeats 1000000 in',f'theorem {th} {bind(free)} :',f'    {app(name,[val(fixed[i]) if i in fixed else a for i,(a,t) in enumerate(args)])} = {val(desired)} := by', '  '+ ' <;> '.join([f'cases {a}' for a,_ in free]+['decide']),'']
                theorem_names.append(th); named+=1
        rule['grid_assignments']=len(vals); rule['positive_assignments']=sum(results); rule['fixture_cases']=len(selected)
    lines.append(f'end {ns}'); lines.append('')
    path=f'CanonLaw/Book{roman(n)}/Canon{n}.lean'; (ROOT/path).parent.mkdir(parents=True,exist_ok=True); (ROOT/path).write_text('\n'.join(lines),encoding='utf-8')
    registry.append({'canon':n,'lean_file':path,'status':'uncompiled_candidate','coverage':'local rule fragments; no whole-canon certification','latin_url':latin(n),'english_url':english(n),'definitions':decls,'theorems':theorem_names,'rules':[{k:v for k,v in rule.items() if k!='code'} for rule in rules]})
# Distinguish amended source pages from legislative instruments.
for entry in registry:
    n=entry['canon']
    if 1671 <= n <= 1691:
        entry['amendment_instrument'] = 'https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html'
    if 1311 <= n <= 1399:
        entry['version_note'] = 'Revised Book VI webpage witness; full amendment reconciliation pending.'
(ROOT/'tests/fixtures/canon_rule_cases.lean').write_text('\n'.join(fixture)+'\n',encoding='utf-8')
(ROOT/'review/semantic-index.json').write_text(json.dumps(registry,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
(ROOT/'review/test-vectors.json').write_text(json.dumps(cases,indent=2)+'\n',encoding='utf-8')
(ROOT/'review/enumeration.json').write_text(json.dumps({'canons':len(rows),'definitions':sum(len(x) for x in rows.values()),'named_boolean_lemmas':named,'fixture_examples':len(cases),'evaluated_assignments':count,'status':'Python specification evaluated; Lean proof elaboration not run'},indent=2)+'\n')
print((ROOT/'review/enumeration.json').read_text())

# Keep the aggregate import in sync with all generated modules.
imports=['CanonLaw.BookI.Canon4','CanonLaw.Core.LocalJudgments']
imports += [r['lean_file'].removesuffix('.lean').replace('/','.') for r in registry]
imports += ['CanonLaw.Proofs.LocalInteractions','CanonLaw.Proofs.ContinuationInteractions','CanonLaw.Review.Foundations','CanonLaw.Review.OfficeAndCapacity','CanonLaw.Review.BooksIIVII','CanonLaw.Review.BooksIIIII','CanonLaw.Review.BooksIIVI','CanonLaw.Review.BooksIVVII','CanonLaw.Review.BacklogIVVII']
(ROOT/'CanonLaw/CandidateBatch.lean').write_text(''.join('import '+m+'\n' for m in imports),encoding='utf-8')
