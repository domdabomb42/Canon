"""Compare corrected extraction with the immutable local audit reproduction.

The tracked output contains hashes, lengths and IDs, never licensed source text.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'audit/reproduction/data/processed/corpus.json'
CURRENT=ROOT/'data/processed/corpus.json'
OUT=ROOT/'results/extraction_changes.json'

def digest(text):
    return hashlib.sha256((text or '').encode('utf-8')).hexdigest() if text is not None else None

def build():
    before={c['id']:c for c in json.loads(BASE.read_text(encoding='utf-8'))['canons']}
    after={c['id']:c for c in json.loads(CURRENT.read_text(encoding='utf-8'))['canons']}
    if set(before)!=set(after):
        raise ValueError('Canon ID inventory changed; investigate before comparing text')
    changes=[]
    for identifier in sorted(before,key=int):
        for language in ('latin','english'):
            old=before[identifier][language]['text']
            new=after[identifier][language]['text']
            if old==new: continue
            category=('unavailable_recovered' if old is None else
                      'suffix_removed_candidate' if old.startswith(new or '') else
                      'text_extended_or_reselected_candidate' if new and old in new else
                      'variant_or_boundary_changed_candidate')
            changes.append({'canon':int(identifier),'language':language,'category':category,
                            'before_length':len(old) if old is not None else None,
                            'after_length':len(new) if new is not None else None,
                            'before_sha256':digest(old),'after_sha256':digest(new),
                            'source_url':after[identifier][language]['url'],
                            'correction_ids':after[identifier][language].get('editorial_corrections',[])})
    changed_ids=sum([q['id'] for q in before[i]['clauses']] != [q['id'] for q in after[i]['clauses']] for i in before)
    result={'baseline':'immutable audit/reproduction/data/processed/corpus.json',
            'classification_note':'Categories describe string relations; they are not a diplomatic source collation.',
            'changed_latin_canons':sum(x['language']=='latin' for x in changes),
            'changed_english_canons':sum(x['language']=='english' for x in changes),
            'changed_clause_id_inventories':changed_ids,'changes':changes}
    OUT.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    return {k:result[k] for k in ('changed_latin_canons','changed_english_canons','changed_clause_id_inventories')}

if __name__=='__main__': print(json.dumps(build(),indent=2))
