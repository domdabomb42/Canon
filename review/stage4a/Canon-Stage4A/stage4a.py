"""Read-only candidate inventory, source packet builder and fail-closed IR validator.
Run from any directory. Writes only under an explicitly selected output directory.
No Lean emission or source certification. Python 3.10+, jsonschema.
"""
import argparse, ast, csv, hashlib, json, re, subprocess, sys
from collections import Counter, defaultdict
from pathlib import Path
HERE=Path(__file__).resolve().parent
TAX=json.loads((HERE/'taxonomy.json').read_text())
def load(p):return json.loads(Path(p).read_text(encoding='utf-8-sig'))
def digest(s):return hashlib.sha256(s.encode('utf-8')).hexdigest()
def dump(p,x):
    p=Path(p);p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
def sha_file(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def book(n):return next(i for i,b in enumerate(TAX['book_bounds'],1) if n<=b)
def check(ok,msg):
    if not ok:raise ValueError(msg)
def unique(xs,key):
    d={}
    for x in xs:
        k=key(x);check(k not in d,f'duplicate: {k}');d[k]=x
    return d

def read_inventory(root):
    p=root/'review/stage1/rule-inventory.json'; rows=load(p)
    check(len(rows)==4135,f'expected frozen candidate count 4135, got {len(rows)}')
    byname=unique(rows,lambda r:r['name'])
    # Match the frozen inventory to all 4,135 existing generator inputs.
    raw={}
    for l in (root/'review/rules.tsv').read_text(encoding='utf-8-sig').splitlines():
        if not l.strip():continue
        n,name,args,expr,note=l.split('|',4); key=(int(n),name)
        check(key not in raw,f'duplicate generator row {key}');raw[key]=(args,expr,note)
    check(len(raw)==len(rows),'TSV / stage1 count mismatch')
    for r in rows:
        key=(r['canon'],r['short_name']);check(key in raw,f'unknown generator row {key}')
        args,expr,note=raw[key]
        expected=[(s.split(':')[0],'Nat' if s.endswith(':n') else 'Bool') for s in args.split()]
        check(expected==[(a['name'],a['type']) for a in r['inputs']],f'argument drift {key}')
        check(expr.strip()==r['expression'],f'expression drift {key}')
    return rows,byname

def triage(root):
    rows,_=read_inventory(root)
    graph=load(root/'review/stage2/semantic-dependency-candidates.json'); dep=defaultdict(list)
    for e in graph:dep[e['source_rule']].append(e['target_canon'])
    out=[]
    for r in rows:
        hints=[TAX['hint_map'].get(x,x) for x in r['category_hints']]; hints=[x if x in TAX['classes'] else 'unclassified' for x in hints]
        source=r['source_provisions']; flags=[]
        if not source:flags.append('no_explicit_mapping')
        if r.get('identity_proxy') or r.get('negated_identity_proxy'):flags.append('identity_proxy')
        if len(source)>1:flags.append('multiple_source_provisions')
        if any(p.get('legislative_comparison') or p['source'].get('known_amendment_instruments') for p in source):flags.append('version_review')
        if dep[r['name']]:flags.append('dependency_review')
        if any(a['type']=='Nat' for a in r['inputs']):flags.append('numeric')
        if 'unclassified' in hints:flags.append('semantic_review')
        modes={TAX['classes'][h][0] for h in hints}
        route='review' if flags or len(modes)!=1 else next(iter(modes))
        out.append({'candidate_id':r['name'],'canon':r['canon'],'book':book(r['canon']),'hints':hints,'shape_id':r['shape_id'],'provisions':[p['id'] for p in source],'flags':flags,'provisional_route':route,'approved':False})
    return out

def local_sources(root, require_versions=True):
    """Index exact local witness text. No version selection or substitution."""
    corpus=load(root/'data/processed/corpus.json');lock=load(root/'data/source_lock.json')['sources'];sources={};verified_urls=set()
    def add(pid,kind,ver,lang,url,text,expected=None,span=None):
        if not text or not url:return
        h=digest(text)
        if expected is not None:check(h==expected,f'witness hash mismatch {pid} {ver} {lang}')
        key=(pid,kind,ver,lang,h,url)
        anchor={'provision_id':pid,'witness_kind':kind,'version_id':ver,'language':lang,'text_sha256':h,'source_url':url,'start':0,'end':len(text),'span_sha256':h}
        sources[key]={**anchor,'anchor':anchor,'text':text,'original_span':span}
    for c in corpus['canons']:
        n=int(c['id'])
        for p in c['clauses']:
            pid=f'CIC:{n}:{p["id"]}'
            # A reconciled corpus can include amendment text; never call it a base witness.
            if p.get('source_version_id'):continue
            for lang,field in [('la','latin'),('en','english')]:
                edition=c.get(field) or {};url=edition.get('url');text=p.get(field+'_text')
                if text and url in lock:
                    if url not in verified_urls:
                        raw=root/'data/raw'/(digest(url)[:16]+'.html')
                        check(raw.is_file() and sha_file(raw)==lock[url]['sha256'],f'locked raw page missing or changed: {url}')
                        verified_urls.add(url)
                    add(pid,'locked_web',None,lang,url,text,span=p.get(field+'_source_span'))
    vp=root/'data/processed/provision_versions.json'
    if require_versions:check(vp.is_file(),'local registered witness corpus missing; reconstruct with existing offline pipeline')
    if vp.is_file():
        registry=load(root/'data/editions/registry.json'); registered=unique(registry['versions'],lambda r:r['id'])
        sys.path.insert(0,str(root/'tools'))
        from subdivisions import split_clauses
        for v in load(vp):
            target=v['target'];n=int(target['canon']);par=target.get('paragraph');item=target.get('item')
            check(v['id'] in registered,f'unregistered version {v["id"]}')
            rv=registered[v['id']];check(rv['target']==target,'registered target mismatch')
            pid=f'CIC:{n}:' + ('main' if par is None else f'p{par}') + (f'i{item}' if item is not None else '')
            for w in v['witnesses']:
                txt=w['text']; meta=registry['sources'][w['source_id']];url=meta['url'];lang=w['language']
                if url not in verified_urls:
                    raw=root/meta['cache_path'];check(raw.is_file() and sha_file(raw)==meta['sha256'],f'registered raw source missing or changed: {url}');verified_urls.add(url)
                check(any(all(w.get(k)==q.get(k) for k in ('source_id','language','slices','text_sha256')) for q in rv['witnesses']),'unregistered witness metadata')
                check(digest(txt)==w['text_sha256'],f'registered witness drift {v["id"]}')
                add(pid,'registered_version',v['id'],lang,url,txt,w['text_sha256'],w.get('slices'))
                if par is None and item is None:
                    for p in split_clauses(txt):add(f'CIC:{n}:{p["id"]}','registered_version',v['id'],lang,url,p['text'],span=w.get('slices'))
    return sources

def packets(root,out,start,end,size):
    rows,_=read_inventory(root);sources=local_sources(root)
    contract=root/'review/stage3/stage4-entry-contract.md'
    check(contract.is_file(),'Stage 3 entry contract missing; use accepted local checkout')
    grouped=defaultdict(list)
    for r in rows:
        if start<=r['canon']<=end:grouped[r['canon']].append(r)
    # Include all available local provisions, even when no candidate rule exists.
    bycanon=defaultdict(list)
    for s in sources.values():
        n=int(s['provision_id'].split(':')[1]);
        if start<=n<=end:bycanon[n].append(s)
    deps=load(root/'review/stage2/semantic-dependency-candidates.json')
    for i in range(start,end+1,size):
        ns=list(range(i,min(i+size,end+1)))
        selected=[r for n in ns for r in grouped[n]]
        witness=[s for n in ns for s in bycanon[n]]
        # Hash match candidate sources independently; a mismatch is a blocker, not a fallback.
        lookup={(s['provision_id'],s['language'],s['text_sha256']) for s in witness}
        gaps=[]
        for r in selected:
            for p in r['source_provisions']:
                for lang,f in [('la','latin_sha256'),('en','english_sha256')]:
                    h=p['source'].get(f)
                    if h and (p['id'],lang,h) not in lookup:gaps.append({'candidate':r['name'],'provision':p['id'],'language':lang,'expected_hash':h})
        dump(out/f'canons-{ns[0]:04d}-{ns[-1]:04d}.json',{'scope':'private local research; witness-specific; not law in force','contract_sha256':sha_file(contract),'inventory_sha256':sha_file(root/'review/stage1/rule-inventory.json'),'canons':ns,'candidates':selected,'witnesses':witness,'missing_candidate_witness_hashes':gaps,'dependency_hints':[e for e in deps if e['source_canon'] in ns]})

def validate(root,ir_path,symbol_path,out):
    import jsonschema
    schema=load(HERE/'rule.schema.json'); validator=jsonschema.Draft202012Validator(schema)
    records=load(ir_path);check(isinstance(records,list),'IR must be JSON array');_,candidates=read_inventory(root);sources=local_sources(root)
    unique(records,lambda r:r['rule_id']); symbols=load(symbol_path);registry=unique(symbols['symbols'],lambda x:x['id']);sorts=set(symbols['sorts']); known_ids={r['rule_id'] for r in records};contract=root/'review/stage3/stage4-entry-contract.md';errors=[];ready=[]
    for r in records:
        try:
            validator.validate(r);rid=r['rule_id']; check(len(set(r['candidate_ids']))==len(r['candidate_ids']),'duplicate candidate IDs')
            for c in r['candidate_ids']:check(c in candidates and candidates[c]['canon']==r['canon'],f'unknown or wrong-canon candidate {c}')
            for a in r['sources']:
                check(a['provision_id'].startswith(f'CIC:{r["canon"]}:'),'wrong-canon source')
                check((a['witness_kind']=='registered_version')==(a['version_id'] is not None),'witness/version mismatch')
                key=tuple(a[k] for k in ('provision_id','witness_kind','version_id','language','text_sha256','source_url'));check(key in sources,'source anchor not found')
                txt=sources[key]['text'];check(0<=a['start']<a['end']<=len(txt),'invalid source span');check(digest(txt[a['start']:a['end']])==a['span_sha256'],'span hash mismatch')
            env={}
            for b in r['binders']:
                check(b['sort'] in sorts and b['name'] not in env,'unknown sort or duplicate binder');env[b['name']]=b['sort']
            used=set()
            def call(name,args,e):
                check(name in registry,f'unknown symbol {name}');s=registry[name];used.add(name)
                check([term(a,e) for a in args]==s['arg_sorts'],f'argument types mismatch {name}');return s['return_sort']
            def term(t,e):
                if t['kind']=='var':check(t['name'] in e,'unbound variable');return e[t['name']]
                if t['kind']=='nat':return 'Nat'
                return call(t['symbol'],t['args'],e)
            def expr(x,e):
                op=x['op']
                if op=='atom':check(call(x['symbol'],x['args'],e)=='Prop','atom must return Prop')
                elif op in ('and','or'):
                    for a in x['args']:expr(a,e)
                elif op=='not':expr(x['arg'],e)
                elif op in ('implies','iff'):expr(x['left'],e);expr(x['right'],e)
                elif op=='compare':
                    a,b=term(x['left'],e),term(x['right'],e);check(a==b and (a=='Nat' or x['relation']=='eq'),'comparison sort mismatch')
                elif op in ('forall','exists'):
                    b=x['binder'];check(b['sort'] in sorts and b['name'] not in e,'invalid quantified binder');expr(x['body'],{**e,b['name']:b['sort']})
            expr(r['guard'],env);expr(r['conclusion']['predicate'],env)
            for e in r['exceptions']:
                check(e['source_index']<len(r['sources']),'exception source index');expr(e['condition'],env)
            # Review status is not certification; templates remain blocked on unbound symbols and unresolved semantics.
            check(r['source_scope']==('recorded_version_only' if any(a['witness_kind']=='registered_version' for a in r['sources']) else 'witness_only'),'source scope mismatch')
            if r['disposition']=='reviewed':
                check(all(r['review'][k] for k in ('source_checked','semantics_checked','contract_checked')) and r['review']['reviewer'],'review attestations missing')
                check(contract.is_file() and symbols.get('contract_sha256')==sha_file(contract),'contract not pinned')
                check(not r['unresolved'] and r['conclusion']['direction']!='unresolved','unresolved interpretation')
                check(all(registry[s].get('status')=='approved' and registry[s].get('lean_name') for s in used),'unapproved symbol')
                check(all(d['status']=='reviewed' for d in r['dependencies']),'unreviewed dependencies')
                for d in r['dependencies']:
                    t=d['target'];check(t in known_ids or t in candidates or any(k[0]==t for k in sources) or t.startswith(('external:','foundation:')),'dependency target not found')
                check(any(a['language']=='la' for a in r['sources']),'Latin witness missing')
                # This first compiler supports only direct formulas. No automatic exception or defeater lowering.
                if r['route']=='template' and not r['exceptions'] and r['conclusion']['direction'] in ('sufficient','necessary','equivalence'):
                    check(TAX['classes'][r['class']][0]=='template','unsupported template class')
                    check(not r['assumptions'],'assumptions require explicit lowering review')
                    check(len({(a['witness_kind'],a['version_id']) for a in r['sources']})==1,'mixed witnesses require custom review')
                    check(not any(d['kind']=='external' for d in r['dependencies']),'external dependency requires custom review')
                    check(r['conclusion']['kind']==r['class'],'conclusion/class mismatch')
                    ready.append(rid)
        except (ValueError,KeyError,TypeError,jsonschema.ValidationError) as e:errors.append({'rule':r.get('rule_id'),'error':str(e)})
    candidate_coverage={k:[] for k in candidates};provision_coverage=defaultdict(list)
    for r in records:
        if not isinstance(r,dict):continue
        for c in r.get('candidate_ids',[]):
            if c in candidate_coverage:candidate_coverage[c].append({'rule':r.get('rule_id'),'disposition':r.get('disposition')})
        for a in r.get('sources',[]):
            if isinstance(a,dict) and 'provision_id' in a:provision_coverage[a['provision_id']].append({'rule':r.get('rule_id'),'disposition':r.get('disposition')})
    dump(out,{'errors':errors,'candidate_coverage':candidate_coverage,'unrepresented_provisions':sorted({k[0] for k in sources}-set(provision_coverage)), 'coverage_is_not_completeness':True,'template_candidates_for_lean_review':ready if not errors else [],'ir_sha256':sha_file(ir_path),'symbols_sha256':sha_file(symbol_path),'contract_sha256':sha_file(contract) if contract.is_file() else None,'generation_authorized':False,'legal_certified':False})
    return 1 if errors else 0

def main():
    p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);s=p.add_subparsers(dest='cmd',required=True)
    t=s.add_parser('inventory');t.add_argument('--out',type=Path,required=True)
    b=s.add_parser('batch');b.add_argument('--out',type=Path,required=True);b.add_argument('--start',type=int,required=True);b.add_argument('--end',type=int,required=True);b.add_argument('--size',type=int,default=5)
    v=s.add_parser('validate');v.add_argument('--ir',type=Path,required=True);v.add_argument('--symbols',type=Path,required=True);v.add_argument('--out',type=Path,required=True)
    a=p.parse_args();root=a.repo.resolve()
    if a.cmd=='inventory':
        rows=triage(root);dump(a.out/'triage.json',rows);dump(a.out/'summary.json',{'total':len(rows),'by_book':dict(Counter(r['book'] for r in rows)),'flags':dict(Counter(f for r in rows for f in r['flags'])),'routes':dict(Counter(r['provisional_route'] for r in rows)),'source_sha256':sha_file(root/'review/stage1/rule-inventory.json'),'semantic_classification_complete':False})
    elif a.cmd=='batch':check(1<=a.start<=a.end<=1752 and a.size>0,'invalid batch range');packets(root,a.out,a.start,a.end,a.size)
    else:return validate(root,a.ir,a.symbols,a.out)
if __name__=='__main__':
    try:sys.exit(main())
    except (ValueError,KeyError,OSError) as e:sys.exit(f'BLOCKED: {e}')
