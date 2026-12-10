"""Consistency checks for audit artifacts; does not modify production."""
import csv
import json
from collections import Counter
from pathlib import Path
from bs4 import BeautifulSoup

ROOT=Path(__file__).resolve().parents[1]
def read(name):
    return json.loads((ROOT/name).read_text(encoding='utf-8'))
def rows(name):
    with (ROOT/'audit'/name).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))

issues=read('audit/issues.json')['issues']
coverage=read('audit/coverage.json')
canons=rows('canon_review.csv')
proofs=rows('proof_review.csv')
findings=rows('findings_review.csv')
assert [int(r['canon']) for r in canons]==list(range(1,1753))
assert len({i['id'] for i in issues})==len(issues)==14
assert Counter(i['severity'] for i in issues)=={'HIGH':5,'MEDIUM':9}
for issue in issues:
    for loc in issue['locations']:
        p=ROOT/loc['file']
        assert p.exists(),p
        assert 1<=loc['line']<=len(p.read_text(encoding='utf-8').splitlines()),loc
    for e in issue['evidence']:
        assert (ROOT/e.split(':')[0]).exists(),e
assert len(proofs)==26
assert sum(r['declaration_kind']=='named_theorem' for r in proofs)==23
assert set(f['finding_id'] for f in findings)==set(f['id'] for f in read('results/candidates.json'))
assert Counter(f['disposition'] for f in findings)=={'confirmed':13,'rejected_as_stated':3,'reclassified':1}
assert sum(r['manual_review_scope']=='targeted aspects in review_note' for r in canons)==54
for value in coverage.values():
    if isinstance(value,dict) and 'percent' in value and value['percent'] is not None:
        assert value['percent']==round(100*value['count']/value['denominator'],6),value
for name in ['AUDIT_REPORT.md','SOL_CORRECTIONS.md','ASTRA_REMAINING.md']:
    assert len((ROOT/name).read_text(encoding='utf-8'))>1000
assert all(r['exit_code']==0 for r in read('audit/verification_runs.json'))
assert all(r['byte_identical'] for r in read('audit/reproduction_results.json')['files'])
assert read('audit/production_unchanged.json')['unchanged']
manifest=read('audit/source_manifest.json')
source_map={r['url']:r for r in read('data/processed/sources.json')}
comparison=[]
for m in manifest:
    if m['matches_production_cache'] is False:
        original=(ROOT/source_map[m['url']]['cache']).read_bytes()
        fresh=(ROOT/m['path']).read_bytes()
        def visible(b):
            return BeautifulSoup(b,'html.parser').get_text(' ',strip=True)
        equal=visible(original)==visible(fresh)
        assert equal
        comparison.append({'url':m['url'],'byte_identical':False,'visible_text_equal':equal})
result={'valid':True,'canon_rows':len(canons),'proof_rows':len(proofs),'finding_rows':len(findings),'issues':len(issues),
        'targeted_manual_canons':54,'production_unchanged':True,'changed_source_comparison':comparison}
(ROOT/'audit/deliverable_validation.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result,indent=2))
