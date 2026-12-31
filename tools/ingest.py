"""Acquire locked Vatican pages and preserve their separate Latin/English witnesses."""
from __future__ import annotations
import argparse
import hashlib
import json
import re
import time
from pathlib import Path
from urllib.parse import urldefrag, urljoin
import requests
from bs4 import BeautifulSoup
from citations import refs
from source_parser import candidates, normalize, select
from subdivisions import split_clauses
from source_parser import language_score
from versions import candidate_instruments

ROOT = Path(__file__).resolve().parents[1]
RAW = ROOT / 'data/raw'
OUT = ROOT / 'data/processed'
BASE = 'https://www.vatican.va/archive/cod-iuris-canonici/'
INDEX = {language:BASE+f'cic_index_{language}.html' for language in ('la','en')}
LOCK = ROOT / 'data/source_lock.json'

def lock_entries() -> dict:
    if not LOCK.exists(): raise FileNotFoundError('data/source_lock.json is required for reproducible acquisition')
    return json.loads(LOCK.read_text(encoding='utf-8'))['sources']

def cached_get(url: str, offline: bool = False) -> tuple[bytes,str,dict]:
    expected=lock_entries().get(url)
    if not expected: raise ValueError(f'Unpinned source URL: {url}')
    RAW.mkdir(parents=True,exist_ok=True)
    path=RAW/(hashlib.sha256(url.encode()).hexdigest()[:16]+'.html')
    if not path.exists():
        if offline: raise FileNotFoundError(f'Missing locked source: {url}')
        response=requests.get(url,timeout=45,headers={'User-Agent':'LeanCanon research corpus builder/0.2'})
        response.raise_for_status()
        data=response.content
        digest=hashlib.sha256(data).hexdigest()
        if digest!=expected['sha256']:
            raise ValueError(f'Source changed; review lock explicitly: {url} expected {expected["sha256"]} got {digest}')
        path.write_bytes(data);time.sleep(0.15)
    data=path.read_bytes();digest=hashlib.sha256(data).hexdigest()
    if digest!=expected['sha256']: raise ValueError(f'Cached source hash differs from lock: {url}')
    metadata={'sha256':digest,'lock_sha256':expected['sha256'],
              'retrieval_record':'locked_cached_bytes; original_download_time_unknown'}
    return data,path.relative_to(ROOT).as_posix(),metadata

def soup_for(data: bytes) -> BeautifulSoup:
    return BeautifulSoup(data.decode('windows-1252',errors='replace'),'html.parser')

def source_links(index: BeautifulSoup, language: str) -> list[dict]:
    result=[];seen=set()
    for anchor in index.find_all('a',href=True):
        url=urldefrag(urljoin(INDEX[language],anchor['href']))[0]
        if not(url.startswith(BASE) and url.endswith('.html')):continue
        filename=url.rsplit('/',1)[-1]
        if language=='la' and not re.fullmatch(r'cic_liber(?:I|II|III|IV|V|VI|VII)_la\.html',filename):continue
        if language=='en' and not re.fullmatch(r'cic_lib\d+-cann\d+-\d+_en\.html',filename):continue
        if url not in seen:
            seen.add(url);result.append({'url':url,'index_heading':normalize(anchor.get_text(' ',strip=True))})
    return result

def source_bounds(url: str) -> tuple[int,int,str]:
    m=re.search(r'cann(\d+)-(\d+)_en',url)
    if m:return int(m[1]),int(m[2]),'en'
    roman=re.search(r'cic_liber(I|II|III|IV|V|VI|VII)_la',url)[1]
    bounds={'I':(1,203),'II':(204,746),'III':(747,833),'IV':(834,1253),
            'V':(1254,1310),'VI':(1311,1399),'VII':(1400,1752)}
    return *bounds[roman],'la'

def parse_canons(data: bytes, url: str) -> dict[str,dict]:
    low,high,language=source_bounds(url)
    return {identifier:select(variants,language,identifier)
            for identifier,variants in candidates(data,low,high,language).items()}

def amendment_index(index: BeautifulSoup) -> list[dict]:
    keywords=('moto proprio','motu proprio','apostolic constitution','ad tuendam fidem','pascite gregem')
    output=[]
    for a in index.find_all('a',href=True):
        label=normalize(a.parent.get_text(' ',strip=True)) if a.parent else ''
        if any(word in label.lower() for word in keywords):
            url=urljoin(INDEX['en'],a['href'])
            if url.startswith('http') and not any(x['url']==url for x in output):
                output.append({'label':label[:300],'url':url,'status':'listed_only_not_applied'})
    return output

def book_number(number:int)->int:
    return 1 if number<=203 else 2 if number<=746 else 3 if number<=833 else 4 if number<=1253 else 5 if number<=1310 else 6 if number<=1399 else 7

def apply_recorded_source_correction(identifier:str, latin:dict)->None:
    path=ROOT/'data/source_corrections.json'
    if not path.exists():return
    for rule in json.loads(path.read_text(encoding='utf-8'))['corrections']:
        if rule.get('active') is False:
            if (rule.get('status') != 'withdrawn_after_published_1983_erratum'
                    or not rule.get('withdrawal_evidence_id')
                    or not rule.get('withdrawal_evidence_path')):
                raise ValueError(f"Withdrawn source correction lacks published evidence: {rule['id']}")
            continue
        if rule['canon']!=identifier or rule.get('language') != 'latin':continue
        original=latin['text']
        observed_count=original.count(rule['observed'])
        if observed_count==1:
            latin.setdefault('raw_selected_text', original)
            latin['text']=original.replace(rule['observed'],rule['editorial_reading'],1)
        elif observed_count==0 and original.count(rule['editorial_reading'])==1:
            # Distinct provision IDs can point to the same canon-level source
            # span. Preserve both correction IDs without applying the same
            # already-verified editorial reading twice.
            pass
        else:
            raise ValueError(f'Source correction {identifier} does not match exactly once or an already-applied reading')
        latin.setdefault('editorial_corrections',[]).append(rule['id'])

def corrective_clause_metadata(identifier: str, clause_id: str, raw_clauses: dict, correction: dict) -> dict:
    """Retain the actual raw clause alongside the controlling alternate witness."""
    raw_clause = raw_clauses.get(clause_id, {}).get("text")
    if not raw_clause or raw_clause.count(correction["observed"]) != 1:
        raise ValueError(f"Corrective source clause {identifier}:{clause_id} does not match the raw witness")
    return {
        "raw_latin_text": raw_clause,
        "source_correction_id": correction["id"],
        "controlling_latin_text": correction["controlling_witness_latin_text"],
        "controlling_source_witness": correction["controlling_witness_coordinates"],
    }

def exact_raw_clause_witness(raw_clause: str, containing_span: dict, page_text: str,
                             url: str, source_sha256: str) -> dict:
    """Locate a corrective clause within its original pinned canon span."""
    start, end = containing_span["start"], containing_span["end"]
    if not 0 <= start < end <= len(page_text):
        raise ValueError(f"Invalid archived canon span: {url}:{start}:{end}")
    containing_text = page_text[start:end]
    if containing_text.count(raw_clause) != 1:
        raise ValueError(f"Raw corrective clause not uniquely located in archived canon: {url}:{start}")
    clause_start = start + containing_text.index(raw_clause)
    return {
        "source_url": url, "source_sha256": source_sha256,
        "coordinate": "normalized_page_text", "start": clause_start,
        "end": clause_start + len(raw_clause),
        "clause_text_sha256": hashlib.sha256(raw_clause.encode("utf-8")).hexdigest(),
        "containing_canon_span": {"start": start, "end": end},
    }


def build(offline:bool)->dict:
    indexes={lang:soup_for(cached_get(url,offline)[0]) for lang,url in INDEX.items()}
    editions={};source_manifest=[]
    for lang in ('la','en'):
        edition={}
        for link in source_links(indexes[lang],lang):
            raw,cache,meta=cached_get(link['url'],offline)
            parsed=parse_canons(raw,link['url'])
            source_manifest.append({**link,'language':lang,'cache':cache,'canons':len(parsed),**meta})
            for identifier,witness in parsed.items():
                if identifier in edition:raise ValueError(f'Duplicate canon {identifier} ({lang})')
                edition[identifier]={**witness,'url':link['url'],'heading':link['index_heading']}
        editions[lang]=edition
    ids=sorted(set(editions['la'])|set(editions['en']),key=int)
    canons=[]
    corrective_source_pages = {}
    correction_file = ROOT / "data/source_corrections.json"
    recorded_corrections = json.loads(correction_file.read_text(encoding="utf-8"))["corrections"] if correction_file.exists() else []
    explicit_source_corrections = {
        (rule["canon"], rule["provision"]): rule
        for rule in recorded_corrections
        if rule.get("active") is not False
        if rule.get("provision") and rule.get("controlling_witness_coordinates")
    }
    assessments=json.loads((ROOT/'data/amendments/witness_assessments.json').read_text(encoding='utf-8'))['assessments']
    for identifier in ids:
        number=int(identifier);latin=editions['la'].get(identifier);english=editions['en'].get(identifier)
        if not latin or not latin['text']:raise ValueError(f'Missing Latin witness {identifier}')
        apply_recorded_source_correction(identifier,latin)
        la={q['id']:q for q in split_clauses(latin['text'])}
        raw_la = {q["id"]: q for q in split_clauses(latin["raw_selected_text"])} if latin.get("raw_selected_text") else {}
        en={q['id']:q for q in split_clauses(english['text'])} if english and english['text'] else {}
        clauses=[]
        for cid in dict.fromkeys([*la,*en]):
            lt=la.get(cid,{}).get('text');et=en.get(cid,{}).get('text')
            alignment=('unreviewed_same_id' if lt is not None and et is not None else
                       'latin_only' if lt is not None else 'english_only')
            english_language=('latin_in_english_page' if et is not None and language_score(et)<-2 else
                              'language_unverified' if et is not None else 'unavailable')
            clauses.append({'id':cid,'text':lt if lt is not None else et,'latin_text':lt,
                            'english_text':et,'alignment_status':alignment,'status':'structural_only',
                            'english_language_status':english_language,
                            'latin_source_span':latin.get('source_span') if lt is not None else None,
                            'english_source_span':english.get('source_span') if et is not None else None})
            correction = explicit_source_corrections.get((identifier, cid))
            if correction:
                metadata = corrective_clause_metadata(identifier, cid, raw_la, correction)
                url = latin["url"]
                if url not in corrective_source_pages:
                    raw, _, source_metadata = cached_get(url, offline)
                    corrective_source_pages[url] = (normalize(soup_for(raw).get_text(" ", strip=True)),
                                                     source_metadata["sha256"])
                page_text, source_sha256 = corrective_source_pages[url]
                metadata["raw_source_witness"] = exact_raw_clause_witness(
                    metadata["raw_latin_text"], latin["source_span"], page_text, url, source_sha256)
                clauses[-1].update(metadata)
        assessment=assessments.get(identifier,{'relation':'unreviewed','instrument':None})
        any_latin_on_english=any(q['english_language_status']=='latin_in_english_page' for q in clauses)
        translation_status=('unavailable_in_source_page' if not english or not english['text'] else
                            'mixed_or_untranslated_English' if any_latin_on_english else
                            'earlier_version_English' if english['version_status']=='earlier' or (latin['selected_marked_new'] and not english['selected_marked_new']) else
                            'unverified_against_current_law')
        if assessment['relation']=='same_2019_amendment_witness':
            translation_status='same_amendment_witness_translation_unverified'
        elif assessment['relation'].startswith('latin_newer'):
            translation_status='earlier_version_English'
        elif assessment['relation']=='mixed_latin_and_english_on_english_page':
            translation_status='mixed_or_untranslated_English'
        canons.append({'id':identifier,'book':book_number(number),'latin':latin,'english':english,
                       'english_translation_status':translation_status,'clauses':clauses,
                       'references':refs(latin['text']),'version_status':'source_edition_unverified_as_current',
                       'hierarchy':{'book':book_number(number),**latin.get('hierarchy',{})},
                       'alignment_status':'unreviewed_version_correspondence',
                       'version_assessment':assessment,
                       'candidate_amendments':candidate_instruments(number)})
    corpus={'snapshot_requested':'2026-12-12','snapshot_verified':False,
            'source_edition_note':'Locked Vatican web witnesses; legislative applicability unresolved.',
            'source_lock':'data/source_lock.json','canons':canons}
    OUT.mkdir(exist_ok=True)
    (OUT/'corpus.json').write_text(json.dumps(corpus,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    (OUT/'sources.json').write_text(json.dumps(source_manifest,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    (ROOT/'data/amendments/index.json').write_text(json.dumps(amendment_index(indexes['en']),ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    return {'latin':len(editions['la']),'english':len(editions['en']),'union':len(canons),'source_pages':len(source_manifest)}

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--offline',action='store_true')
    print(json.dumps(build(parser.parse_args().offline),indent=2))
