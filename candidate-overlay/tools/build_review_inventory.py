"""Text-free full-Code review inventory; never labels a source pointer semantic work."""
from pathlib import Path
import csv, json, re, argparse, hashlib
ROOT=Path(__file__).resolve().parents[1]
BOOKS=[(1,203),(204,746),(747,833),(834,1253),(1254,1310),(1311,1399),(1400,1752)]
ROMAN=['I','II','III','IV','V','VI','VII']
PAGES=[[(1,6),(7,22),(23,28),(29,34),(35,93),(94,95),(96,123),(124,128),(129,144),(145,196),(197,199),(200,203)],[(204,207),(208,329),(330,367),(368,430),(431,459),(460,572),(573,606),(607,709),(710,730),(731,746)],[(747,755),(756,780),(781,792),(793,821),(822,833)],[(834,878),(879,958),(959,997),(998,1165),(1166,1190),(1191,1204),(1205,1243),(1244,1253)],[(1254,1310)],[(1311,1363),(1364,1399)],[(1400,1500),(1501,1670),(1671,1716),(1717,1731),(1732,1752)]]

def make_inventory():
    rules={r['canon']:r for r in json.loads((ROOT/'review/semantic-index.json').read_text())}
    rows=[]
    for n in range(1,1753):
        b=next(i for i,(a,z) in enumerate(BOOKS,1) if a<=n<=z); roman=ROMAN[b-1]
        a,z=next((a,z) for a,z in PAGES[b-1] if a<=n<=z)
        row=dict(canon=n,book=b,latin_url=f'https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liber{roman}_la.html',english_url=f'https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib{b}-cann{a}-{z}_en.html',repository_structural_module=f'CanonLaw/Book{roman}/Generated.lean',semantic_module='',status='pending_semantic_translation',local_rules=0,source_fingerprint_verified=False,kernel_verified=False,full_canon_certified=False,notes='No individual semantic review completed in this batch.')
        if n in rules:
            r=rules[n];row.update(semantic_module=r['lean_file'],status='candidate_local_rules_uncompiled',local_rules=len(r['rules']),notes='Scope limited to listed rule fragments; source classification, omissions and version require review.')
            if n in {111,112,230,237,242,265,295,296}:row['notes']+=' Amendment-sensitive; some rules historical or restricted to an unchanged fragment.'
        elif n==4:
            row.update(semantic_module='CanonLaw/BookI/Canon4.lean',status='candidate_prior_package_uncompiled',notes='Copied earlier detailed model; alternate interpretations; includes narrow c.526 exception fragment.')
        elif n in {1,2,3,108,109}:
            row.update(semantic_module=f'CanonLaw/BookI/Canon{n}.lean' if n<4 else 'CanonLaw/BookI/Kinship.lean',status='baseline_semantic_fragment',notes='Existing repository baseline; prior build reported, not reverified here.')
        elif n==526:
            row['notes']='Narrow exception fragment exists in Canon4.apply526; no independent review or full local module.'
        rows.append(row)
    assert [r['canon'] for r in rows]==list(range(1,1753))
    with (ROOT/'review/all-canons.csv').open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    (ROOT/'review/all-canons.json').write_text(json.dumps(rows,indent=2)+'\n')
    return rows

def queue(corpus:Path,out:Path):
    """Generate one task per parsed provision, without copying copyrighted text.
    Parsed divisions may be wrong; the review step must reconcile them with Latin."""
    data=json.loads(corpus.read_text(encoding='utf-8')); by_id={int(c['id']):c for c in data['canons']}
    if len(data['canons'])!=1752 or set(by_id)!=set(range(1,1753)): raise ValueError('Corpus numbering missing or duplicate')
    rows=[]
    for n in range(1,1753):
        c=by_id[n]
        for p in c['clauses']:
            latin=p.get('latin_text'); english=p.get('english_text')
            rows.append(dict(canon=n,provision=p['id'],latin_sha256=hashlib.sha256(latin.encode()).hexdigest() if latin else None,english_sha256=hashlib.sha256(english.encode()).hexdigest() if english else None,status='needs_independent_source_and_semantic_review',required=['verify witness and version','adjudicate division and bilingual correspondence','classify rule and modalities','write typed conditions and conclusion','prove consequences and countermodels','verify Lean and dependencies']))
    out.write_text(json.dumps(rows,indent=2)+'\n',encoding='utf-8')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--corpus',type=Path);p.add_argument('--out',type=Path,default=ROOT/'review/provision-queue.json');a=p.parse_args();make_inventory()
    if a.corpus:queue(a.corpus,a.out)
