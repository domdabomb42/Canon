from pathlib import Path
import sys,json,hashlib,re,collections,shutil,datetime,subprocess,os
from bs4 import BeautifulSoup
HERE=Path(__file__).resolve().parent
WORK=HERE.parents[3]
ROOT=WORK.parent/'Canon'
MIRROR=ROOT/'review/audit/comprehensive-semantic/worker-1'
INV=json.loads((MIRROR.parent/'inventory.json').read_text(encoding='utf-8'))
ASSIGNMENTS_PATH=MIRROR.parent/'assignments-v2.json'
ASSIGNMENTS_BYTES=ASSIGNMENTS_PATH.read_bytes()
ASSIGNMENTS_HASH='ed9f324238bef117a4c2e49fc2c0aade1ea435747fe3c313aead990942835a33'
assert hashlib.sha256(ASSIGNMENTS_BYTES).hexdigest()==ASSIGNMENTS_HASH
ASSIGNMENTS=json.loads(ASSIGNMENTS_BYTES)
assert ASSIGNMENTS['generation']=='six-worker-v2-20261220'
ASSIGNED=next(w for w in ASSIGNMENTS['workers'] if w['worker']==1)
INVENTORY_BY_ID={r['stable_id']:r for r in INV['provisions']}
ROWS=[INVENTORY_BY_ID[stable_id] for stable_id in ASSIGNED['provision_ids']]
assert len(ROWS)==ASSIGNED['count']==792
SOURCES=json.loads((ROOT/'data/processed/sources.json').read_text(encoding='utf-8'))
LOCK=json.loads((ROOT/'data/source_lock.json').read_text(encoding='utf-8'))['sources']
RUBRIC={'PASS','MINOR','MAJOR','CRITICAL','UNRESOLVED'}
def load_records():
    p=HERE/'assessments.jsonl'
    records=[json.loads(x) for x in p.read_text(encoding='utf-8').splitlines() if x.strip()] if p.exists() else []
    assert [r['stable_id'] for r in records]==[r['stable_id'] for r in ROWS[:len(records)]]
    return records
def normalize(x): return re.sub(r'\s+',' ',x.replace('\xa0',' ')).strip()
def evidence(r, lang):
    text=r.get('latin_text' if lang=='la' else 'english_text')
    witness=r.get('source_witness' if lang=='la' else 'translation_witness') or {}
    span=r.get('latin_source_span' if lang=='la' else 'english_source_span') or witness
    url=witness.get('source_url')
    if not text: return dict(status='unavailable',url=url)
    if lang=='la' and witness.get('source_id'):
        # Re-read the locked instrument bytes and registered hashed slices.
        sys.path.insert(0,str(WORK/'tools'))
        from stage5_applicability_review import exact_registered_clause_witness, registered_source_blocks
        verified,reason=exact_registered_clause_witness(r,text)
        if verified:
            loaded=registered_source_blocks(witness['source_id'])
            source,blocks=loaded
            pieces=[blocks[q['paragraph_index']][q['start']:q['end']] for q in verified['slices']]
            actual=' '.join(pieces)
            assert actual==text
            return dict(status='pinned_registered_clause_verified',url=verified['source_url'],
                        cache=source['cache_path'],sha256=verified['source_sha256'],locked=True,
                        exact_span=actual,text=text,registered_coordinates=verified)
        return dict(status=reason or 'registered_clause_resolution_pending',url=url,text=text)
    if lang=='en' and (witness.get('source_id') or r.get('version_track')=='registered_amendment_witness'):
        # A registered translation is an independent, version-specific witness.
        sys.path.insert(0,str(WORK/'tools'))
        from stage5_applicability_review import registered_source_blocks, edition_registry_data
        registry=edition_registry_data()
        version_id=r['stable_id'].rsplit('@',1)[1]
        versions=[v for v in registry['versions'] if v['id']==version_id and int(v['target']['canon'])==int(r['canon'])]
        if len(versions)!=1:
            return dict(status='registered_english_version_unresolved',url=url,text=text)
        if not witness.get('source_id') and versions[0]['target'].get('paragraph') is None:
            return dict(status='registered_english_clause_coordinates_pending',url=url,text=text)
        translations=[w for w in versions[0]['witnesses'] if w['language']=='en' and
                      (not witness.get('source_id') or w['source_id']==witness['source_id'])]
        if len(translations)!=1:
            return dict(status='registered_english_witness_unresolved',url=url,text=text)
        translation=translations[0]
        loaded=registered_source_blocks(translation['source_id'])
        if not loaded:
            return dict(status='registered_english_bytes_unavailable',url=url,text=text)
        source,blocks=loaded
        if source.get('integrity_error') or source['actual_sha256']!=witness.get('source_sha256') or source['url']!=url:
            return dict(status='registered_english_source_mismatch',url=url,text=text)
        slices=translations[0]['slices']
        pieces=[]
        for portion in slices:
            i,start,end=(portion[k] for k in ('paragraph_index','start','end'))
            assert 0<=i<len(blocks) and 0<=start<end<=len(blocks[i])
            piece=blocks[i][start:end]
            assert hashlib.sha256(piece.encode('utf-8')).hexdigest()==portion['sha256']
            pieces.append(piece)
        actual=' '.join(pieces)
        full_hash=hashlib.sha256(actual.encode('utf-8')).hexdigest()
        assert actual==text and full_hash==translation['text_sha256']
        verified_slices=[dict(paragraph_index=s['paragraph_index'],start=s['start'],end=s['end'],slice_sha256=s['sha256']) for s in slices]
        if witness.get('slices'):
            assert witness['witness_text_sha256']==full_hash and witness['slices']==verified_slices
        coordinates={**witness,'source_id':translation['source_id'],'coordinate':'normalized_registered_block_text',
                     'slices':verified_slices,'witness_text_sha256':full_hash}
        return dict(status='pinned_registered_clause_verified',url=url,cache=source['cache_path'],sha256=source['actual_sha256'],locked=True,exact_span=actual,text=text,registered_coordinates=coordinates)
    possible=[s for s in SOURCES if s['language']==lang]
    if url: possible=[s for s in possible if s['url']==url]
    elif lang=='la': possible=[s for s in possible if s['url'].endswith('cic_liberI_la.html')]
    else:
        n=r['canon']
        possible=[s for s in possible if (m:=re.search(r'-cann(\d+)-(\d+)_en',s['url'])) and int(m.group(1))<=n<=int(m.group(2))]
    if len(possible)!=1:return dict(status='source_resolution_pending',url=url,text=text)
    s=possible[0]
    raw=(ROOT/s['cache']).read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    page=normalize(BeautifulSoup(raw.decode('windows-1252',errors='replace'),'html.parser').get_text(' ',strip=True))
    start,end=span.get('start'),span.get('end')
    exact=page[start:end] if start is not None and end is not None else None
    locked=digest==LOCK[s['url']]['sha256']
    if lang=='en' and locked and r['stable_id']=='CIC:230:p1@archive-be259afe3e25' and exact is None:
        sys.path.insert(0,str(WORK/'tools'))
        from stage4_book2_coverage import exact_c230_p1_english_split
        meta=json.loads((HERE/'supplemental-sources/c230p1-archive-english-split-witness.json').read_text(encoding='utf-8'))
        assert meta['stable_id']==r['stable_id'] and meta['source_sha256']==digest
        assert meta['full_page_sha256']==hashlib.sha256(page.encode('utf-8')).hexdigest()
        source=dict(url=s['url'],sha256=digest,lock_sha256=LOCK[s['url']]['sha256'])
        recovered=exact_c230_p1_english_split(text,meta['containing_canon_span'],page,source)
        assert recovered is not None
        assert recovered['slices']==meta['slices'] and recovered['editorial_interruption']==meta['editorial_interruption']
        actual=' '.join(page[x['start']:x['end']] for x in recovered['slices'])
        assert actual==text and hashlib.sha256(actual.encode('utf-8')).hexdigest()==meta['clause_text_sha256']
        return dict(status='pinned_page_split_clause_verified',url=s['url'],cache=s['cache'],sha256=digest,locked=True,exact_span=actual,text=text,split_coordinates=recovered)
    match=bool(exact and normalize(text) in normalize(exact))
    return dict(status='pinned_page_clause_verified' if locked and match else 'pinned_page_or_span_mismatch',url=s['url'],cache=s['cache'],sha256=digest,locked=locked,span={'start':start,'end':end},exact_span=exact,text=text)
def modulepath(m):return m.removesuffix('.lean').replace('/','.') if '/' in m else m
def update(records):
    count=len(records)
    cp=dict(worker=1,assignment_generation=ASSIGNMENTS['generation'],assignment_manifest_sha256=ASSIGNMENTS_HASH,completed=sum(a.get("verification_status")=="passed" for a in records),assessed=count,next_id=ROWS[count]['stable_id'] if count<len(ROWS) else None,assigned=len(ROWS),verified_batches=[],pending_compile=sum(a.get('verification_status')!='passed' for a in records))
    old=HERE/'checkpoint.json'
    if old.exists():
        # Preserve prior batch dispositions and resume metadata while adding an item.
        previous=json.loads(old.read_text(encoding='utf-8'))
        cp={**previous,**{k:v for k,v in cp.items() if k!='verified_batches'}}
    batch=(count-1)//50+1 if count else 1
    batch_records=records[(batch-1)*50:count]
    if batch_records:
        cp['partial_batch_preparation']={
            'batch':batch,'count':len(batch_records),
            'start_id':batch_records[0]['stable_id'],'end_id':batch_records[-1]['stable_id'],
            'individual_compiles_passed':sum(r.get('verification_status')=='passed' for r in batch_records),
            'regression_proofs':sum(len(re.findall(r'^#print axioms ',r.get('regression',''),re.M)) for r in batch_records),
            'status':'all_items_passed_pending_batch_gates' if len(batch_records)==50 else 'in_progress'}
    cp['assessments_sha256']=hashlib.sha256((HERE/'assessments.jsonl').read_bytes()).hexdigest()
    if count:
        fixture=WORK/records[-1]['regression_file']
        cp['latest_regression_fixture_sha256']=hashlib.sha256(fixture.read_bytes()).hexdigest()
    temp=old.with_suffix('.json.tmp')
    temp.write_text(json.dumps(cp,indent=2)+'\n',encoding='utf-8')
    temp.replace(old)
    severities=collections.Counter(a['initial_severity'] for a in records)
    (HERE/'progress.md').write_text(f'# Worker 1\n\n{count}/{len(ROWS)} provision comparisons recorded.\n\nInitial severity counts: {dict(severities)}.\n\nCorrections: {sum(a["corrected"] for a in records)}. Pending compilation: {cp["pending_compile"]}.\n\nNext: {cp["next_id"]}.\n',encoding='utf-8')
    if os.environ.get('WORKER1_MIRROR_PROGRESS')=='1':
        for name in ['assessments.jsonl','checkpoint.json','progress.md']: shutil.copyfile(HERE/name,MIRROR/name)
def save_record(a):
    records=load_records()
    r=ROWS[len(records)]
    assert a['stable_id']==r['stable_id']
    assert a['initial_severity'] in RUBRIC and a['final_severity'] in RUBRIC
    assert a.get('semantic_comparison') and a.get('boundary_case') and a.get('regression')
    a.update(canon=r['canon'],clause=r['clause'],worker=1,version_track=r.get('version_track','reconciled_archive_witness'),module=r['lean_module'],mapped_declarations=r['lean_declarations'],latin_evidence=evidence(r,'la'),english_evidence=evidence(r,'en'),translation_status=r.get('english_language_status'),law_in_force_certified=False,assessed_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
    if a['english_evidence']['status']=='pinned_page_split_clause_verified':
        a['translation_status']='versioned_translation_available'
    if a['latin_evidence']['status'] not in {'pinned_page_clause_verified','pinned_registered_clause_verified'}: a['source_blocker']=a['latin_evidence']['status']
    a['verification_status']='pending'
    (HERE/'pending_assessment.json').write_text(json.dumps(a,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    batch=(len(records)//50)+1
    test=WORK/'tests/fixtures'/f'comprehensive_semantic_worker_1_batch_{batch:03}.lean'
    src=test.read_text(encoding='utf-8') if test.exists() else ''
    imports=set(re.findall(r'^import (\S+)',src,flags=re.M))
    imports.add(modulepath(r['lean_module']))
    imports.update(modulepath(m) for m in r.get('supporting_lean_modules', []))
    imports.update(modulepath(m) for m in r.get('mapping_modules', []))
    src=re.sub(r'^import .*\n','',src,flags=re.M).lstrip('\n')
    marker=f'-- {r["stable_id"]}\n'
    if marker in src:
        # The fixture may have been written before a crash interrupted the receipt append.
        prior, pending=src.split(marker,1)
        assert pending.strip()==a['regression'].strip()
        src=prior.rstrip('\n')+'\n'
    a['regression_file']=test.relative_to(WORK).as_posix()
    env = dict(os.environ, LEAN_PATH=str(WORK/'.lake/build/lib/lean'))
    current=WORK/'tmp/worker1-current.lean'
    current.parent.mkdir(exist_ok=True)
    current_imports={modulepath(r['lean_module'])}
    current_imports.update(modulepath(m) for m in r.get('supporting_lean_modules', []))
    current_imports.update(modulepath(m) for m in r.get('mapping_modules', []))
    mapping=a.get('post_repair_mapping') or [
        name if name.startswith('CanonLaw.') else f'{modulepath(r["lean_module"])}.{name}'
        for name in a['mapped_declarations']
    ]
    mapping_commands=''.join(f'#print axioms {name}\n' for name in mapping)
    current.write_text(''.join(f'import {m}\n' for m in sorted(current_imports))+'\n'+a['regression']+'\n'+mapping_commands,encoding='utf-8')
    try:
        proc=subprocess.run(['lean','-j','1',str(current.relative_to(WORK))],cwd=WORK,env=env,capture_output=True,text=True,encoding='utf-8',errors='replace',timeout=180)
    except subprocess.TimeoutExpired:
        (HERE/'pending_assessment.json').write_text(json.dumps(a,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        raise
    output=proc.stdout+proc.stderr
    print(output.encode(sys.stdout.encoding or 'utf-8',errors='backslashreplace').decode(sys.stdout.encoding or 'utf-8'))
    regression_names=set(re.findall(r'^#print axioms (\S+)',a['regression'],re.M))
    expected=regression_names | set(mapping)
    axiom_pattern=re.compile(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",re.M)
    inspected={m[1]:[] if m[2] is None else [x.strip() for x in m[2].split(',') if x.strip()] for m in axiom_pattern.finditer(output)}
    unapproved={name:deps for name,deps in inspected.items() if set(deps)-{'propext','Quot.sound'}}
    if proc.returncode or 'sorryAx' in output or unapproved or not regression_names or expected!=set(inspected):
        (HERE/'pending_assessment.json').write_text(json.dumps(a,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        raise SystemExit('Regression did not pass; checkpoint unchanged')
    test.write_text(''.join(f'import {m}\n' for m in sorted(imports))+'\n'+src+f'\n-- {r["stable_id"]}\n'+a['regression']+'\n',encoding='utf-8')
    a['verification_status']='passed'
    a['verification_command']='lean -j 1 tmp/worker1-current.lean (per-clause regression from '+a['regression_file']+'; private worktree LEAN_PATH)'
    a['verification_output']=output
    a['verified_axiom_dependencies']={name:inspected[name] for name in sorted(regression_names)}
    a['verified_mapping_axiom_dependencies']={name:inspected[name] for name in mapping}
    a['source_link_verification_status']='mapped_declarations_compiled_and_axioms_inspected'
    records.append(a)
    with (HERE/'assessments.jsonl').open('a',encoding='utf-8') as fh:fh.write(json.dumps(a,ensure_ascii=False)+'\n')
    update(records)
    (HERE/'pending_assessment.json').unlink(missing_ok=True)
if __name__=='__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    if sys.argv[1]=='record': save_record(json.load(sys.stdin))
    else:
        r=ROWS[len(load_records())]
        print(json.dumps({k:r.get(k) for k in ('stable_id','latin_text','english_text','lean_module','lean_declarations','interpretive_blocker','blocker')},ensure_ascii=False,indent=2))
        print(json.dumps(evidence(r,'la'),ensure_ascii=False,indent=2))
        print(json.dumps(evidence(r,'en'),ensure_ascii=False,indent=2))
