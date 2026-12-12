"""Historical audit inventory and explicit provision mapping; no semantic completion claims."""
import argparse,csv,hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
REVIEW=ROOT/'review'
def read_json(path): return json.loads(path.read_text(encoding='utf-8'))
def sha(s): return hashlib.sha256(s.encode('utf-8')).hexdigest() if s is not None else None

def build(corpus=None):
    h=read_json(REVIEW/'historical-subdivision-encoding.json'); encoded=''.join(h['encoded'])
    assert len(encoded)==3504
    old={n+1:h['patterns'][int(encoded[n*2:n*2+2],36)].split(',') for n in range(1752)}
    assert sum(map(len,old.values()))==h['expected_count']==3133
    inv={r['canon']:r for r in read_json(REVIEW/'all-canons.json')}
    idx={r['canon']:r for r in read_json(REVIEW/'semantic-index.json')}
    direct={}
    for map_file in ('foundations-provision-map.tsv','books-ii-vii-provision-map.tsv'):
        for line in (REVIEW/map_file).read_text().splitlines():
            if not line or line.startswith('#'): continue
            n,p,names,note=line.split('|',3); key=(int(n),p); assert key not in direct
            direct[key]=(names.split(','),note)
    corrections=read_json(REVIEW/'reviewed-subdivision-corrections.json')
    local=None
    if corpus:
        rows=read_json(corpus)['canons']; local={int(r['id']):r for r in rows}
        assert len(rows)==len(local)==1752 and set(local)==set(inv)
    output=[]; missing_direct=[]
    for n in range(1,1753):
        # Historical audit includes a demonstrably spurious paragraph at c.35.
        # Preserve it separately rather than reporting it as an authoritative subdivision.
        if local is not None:
            provisions={p['id']:p for p in local[n]['clauses']}
            assert len(provisions)==len(local[n]['clauses'])
        else:
            ids=corrections.get(str(n),{}).get('reviewed',old[n])
            provisions={p:{} for p in ids}
        for p,source in provisions.items():
            row=dict(canon=n,provision=p,historical_ids=old[n],historical_parser_flag=n in h['flags'],inventory_basis='local_processed_corpus' if local else 'historical_audit_with_reviewed_corrections',latin_url=inv[n]['latin_url'],english_url=inv[n]['english_url'],latin_sha256=sha(source.get('latin_text')),english_sha256=sha(source.get('english_text')),source_alignment=source.get('alignment_status'),semantic_module=inv[n]['semantic_module'],source_linkage_status='unreviewed',candidate_rules=[],review_note='Requires separate Latin and English review; no inference of completeness from a canon-level rule.',source_and_version_certified=False,all_consequences_formalized=False,kernel_verified=False,legal_review_approved=False)
            if (n,p) in direct:
                names,note=direct[n,p]; row.update(candidate_rules=names,source_linkage_status=('explicit_provision_mapping_candidate_review' if note.startswith('[candidate_review_only]') else 'explicit_provision_mapping_reviewed_web_witness'),review_note=note)
            elif n in idx:
                # Automatic hints only. Never assign coverage from a text label or number.
                match=re.fullmatch(r'p(\d+)(?:i(\d+))?',p)
                for rule in idx[n]['rules']:
                    # Broad paragraph labels are not evidence of item-level mapping.
                    if p=='main' and len(provisions)==1: row['candidate_rules'].append(rule['name'])
                    elif match and match[2] is None and re.search(r'§\s*'+match[1]+r'\b',rule['meaning']): row['candidate_rules'].append(rule['name'])
                    elif match and match[2] is not None and re.search(r'§\s*'+match[1]+r'\s*n\.\s*'+match[2]+r'\b',rule['meaning']): row['candidate_rules'].append(rule['name'])
                if row['candidate_rules']: row['source_linkage_status']='automatic_candidate_hint_not_reviewed'
            output.append(row)
        if local:
            missing_direct.extend(f'{n}:{p}' for c,p in direct if c==n and p not in provisions)
    mapped={(x['canon'],x['provision']) for x in output if x['source_linkage_status'].startswith('explicit_')}
    if not local: assert mapped==set(direct), (set(direct)-mapped,mapped-set(direct))
    # Every explicit link must exist in a production source, not just a comment.
    for n,p in mapped:
        names=direct[n,p][0]; f=ROOT/inv[n]['semantic_module']; text=f.read_text()
        declared=set(re.findall(r'^\s*(?:def|theorem|lemma|abbrev|instance)\s+([\w\'!?]+)',text,re.M))
        assert set(names)<=declared,(n,p,set(names)-declared)
    outname='local-provision-ledger' if local else 'provision-ledger'
    (REVIEW/(outname+'.json')).write_text(json.dumps(output,indent=2,ensure_ascii=False)+'\n')
    with (REVIEW/(outname+'.csv')).open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(output[0]));w.writeheader()
        for x in output:w.writerow({k:(';'.join(v) if isinstance(v,list) else v) for k,v in x.items()})
    stats=dict(historical_records=3133,historical_parser_flagged_canons=len(h['flags']),ledger_rows=len(output),explicitly_mapped_provisions=len(mapped),explicitly_mapped_canons=len({n for n,p in mapped}),automatic_hints=sum(x['source_linkage_status']=='automatic_candidate_hint_not_reviewed' for x in output),unmapped=sum(x['source_linkage_status']=='unreviewed' for x in output),local_corpus_loaded=local is not None,local_mapping_discrepancies=missing_direct,fully_certified_provisions=0)
    (REVIEW/(outname+'-summary.json')).write_text(json.dumps(stats,indent=2)+'\n');print(json.dumps(stats,indent=2))
    return output
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--corpus',type=Path);p.add_argument('--require-complete',action='store_true');a=p.parse_args();rows=build(a.corpus)
    if a.require_complete and (not a.corpus or not all(r['source_and_version_certified'] and r['all_consequences_formalized'] and r['kernel_verified'] and r['legal_review_approved'] for r in rows)):
        raise SystemExit('Completion gate failed: authoritative subdivision, semantic, kernel and legal-review certifications remain incomplete.')
