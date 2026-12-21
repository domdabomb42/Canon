"""Build a source-indexed amendment catalogue; no law-in-force selection is inferred."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import requests
from bs4 import BeautifulSoup
from edition_registry import normalize

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'data/amendments/ledger.json'
INDEX=ROOT/'data/amendments/index.json'
MANIFEST=ROOT/'data/amendments/instrument_lock.json'

REVIEWED=[
 ('ad_tuendam_fidem_1998','1998-05-18',None,[750,1371],
  'https://www.vatican.va/content/john-paul-ii/en/motu_proprio/documents/hf_jp-ii_motu-proprio_30061998_ad-tuendam-fidem.html',
  'Section 4(A) registers canon 750 §2 and republication of canon 1371, adding canon 750 §2 rejection to n.1; heading and n.2 have unchanged substantive wording. The 1998 effective date remains unresolved; the registered 2021 Book VI replacement is a separate version.'),
 ('omnium_in_mentem_2009','2009-10-26',None,[1008,1009,1086,1117,1124],
  'https://www.vatican.va/content/benedict-xvi/en/apost_letters/documents/hf_ben-xvi_apl_20091026_codex-iuris-canonici.html',
  'Articles 1–5 change the five listed CIC canons.'),
 ('mitis_iudex_2015','2015-08-15','2015-12-08',list(range(1671,1692)),
  'https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio_20150815_mitis-iudex-dominus-iesus.html',
  'Instrument explicitly reforms canons 1671–1691 and states effective date.'),
 ('de_concordia_2016','2016-05-31',None,[111,112,535,868,1108,1109,1111,1112,1116,1127],
  'https://www.vatican.va/content/francesco/la/apost_letters/documents/papa-francesco-lettera-ap_20160531_de-concordia-inter-codices.html',
  'Articles 1–11 replace specified provisions or add paragraphs; effective date needs separate verification.'),
 ('magnum_principium_2017','2017-09-03','2017-10-01',[838],
  'https://www.vatican.va/content/francesco/la/apost_letters/documents/papa-francesco-lettera-ap_20170903_magnum-principium.html',
  'Restates canon 838 with changes to paragraphs 2 and 3; closing provision expressly states effect from 1 October 2017.'),
 ('communis_vita_2019','2019-03-19','2019-04-10',[694,729],
  'https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio-20190319_communis-vita.html',
  'Articles 1–2 replace canons 694 and 729.'),
 ('authenticum_charismatis_2020','2020-11-01','2020-11-10',[579],
  'https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio-20201101_authenticum-charismatis.html',
  'Replaces canon 579.'),
 ('spiritus_domini_2021','2021-01-10','2021-01-11',[230],
  'https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio-20210110_spiritus-domini.html',
  'Replaces canon 230 §1; effective on publication, whose calendar date needs verification.'),
 ('pascite_gregem_dei_2021','2021-05-23','2021-12-08',list(range(1311,1400)),
  'https://www.vatican.va/content/francesco/en/apost_constitutions/documents/papa-francesco_costituzione-ap_20210523_pascite-gregem-dei.html',
  'Promulgates revised Book VI and abrogates the prior Book VI on 8 December 2021; provision mapping remains to be collated.'),
 ('competentias_2022','2022-02-11','2022-02-15',[237,242,265,604,686,688,699,700,775,1308,1310],
  'https://www.vatican.va/content/francesco/en/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html',
  'Articles 1–10 specify these eleven CIC canons; CCEO references are not entered as CIC amendments.'),
 ('recognitum_2022','2022-04-26','2022-04-26',[695],
  'https://www.vatican.va/content/francesco/la/motu_proprio/documents/20220426-motu-proprio-recognitum-librum-vi.html',
  'Replaces canon 695 §1; effective on publication in L’Osservatore Romano. Issue 94 records publication on 26 April 2022. See the edition registry for the newspaper and date evidence.'),
 ('prelatures_2023','2023-08-08','2023-08-08',[295,296],
  'https://www.vatican.va/content/francesco/it/motu_proprio/documents/20230808-motu-proprio-prelature-personali.html',
  'Articles 1–3 modify canon 295 §§1–2 and canon 296; effective date is publication day, not inferred from signature date.'),
 ('expedit_2023','2023-04-02','2023-05-07',[700],
  'https://www.vatican.va/content/francesco/en/motu_proprio/documents/20230402-motu-proprio-expedit-ut-iura.html',
  'Replaces ten days with thirty in canon 700; specifies effective date.'),
]

def verify_source(identifier:str,url:str,source:dict,offline:bool):
    path=ROOT/'data/raw/instruments'/f'{identifier}.html'
    path.parent.mkdir(parents=True,exist_ok=True)
    if not path.exists():
        audit_path=ROOT/source.get('audit_evidence_path','')
        if source.get('audit_evidence_path') and audit_path.exists():
            data=audit_path.read_bytes()
        elif not offline:
            response=requests.get(url,timeout=45,headers={'User-Agent':'LeanCanon research corpus builder/0.2'})
            response.raise_for_status();data=response.content
        else:
            raise FileNotFoundError(f'Missing locked instrument: {identifier}')
        if hashlib.sha256(data).hexdigest()!=source['sha256']:
            raise ValueError(f'Instrument changed: {identifier}')
        path.write_bytes(data)
    if hashlib.sha256(path.read_bytes()).hexdigest()!=source['sha256']:
        raise ValueError(f'Cached instrument differs from lock: {identifier}')

def reconstruct_nontextual_source_witnesses(effect: dict, offline: bool = True) -> list[dict]:
    """Reconstruct exact source slices for supplementary authority instruments."""
    witnesses = effect.get('source_witnesses', [])
    reconstructed = []
    for witness in witnesses:
        if not witness.get('slices'):
            raise ValueError(f"Missing supplementary source slices: {witness['id']}")
        verify_source(witness['id'], witness['url'], witness, offline)
        path = ROOT / 'data/raw/instruments' / f"{witness['id']}.html"
        if path.relative_to(ROOT).as_posix() != witness['cache_path']:
            raise ValueError(f"Supplementary source cache path differs: {witness['id']}")
        soup = BeautifulSoup(path.read_bytes().decode(witness['encoding']), 'html.parser')
        blocks = [normalize(block.get_text(' ', strip=True)) for block in soup.select(witness['block_selector'])]
        slices = []
        for span in witness['slices']:
            index, start, end = span['paragraph_index'], span['start'], span['end']
            if not 0 <= index < len(blocks) or not 0 <= start < end <= len(blocks[index]):
                raise ValueError(f"Invalid supplementary source coordinates: {witness['id']}")
            text = blocks[index][start:end]
            if hashlib.sha256(text.encode('utf-8')).hexdigest() != span['sha256']:
                raise ValueError(f"Supplementary source slice hash mismatch: {witness['id']}")
            slices.append({**span, 'text': text})
        reconstructed.append({**witness, 'slices': slices})
    return reconstructed


def verify_nontextual_source_witnesses(effect: dict, offline: bool = True) -> bool:
    return bool(reconstruct_nontextual_source_witnesses(effect, offline))


def build(offline:bool=False):
    manifest=json.loads(MANIFEST.read_text(encoding='utf-8'))['sources']
    discovery=json.loads(INDEX.read_text(encoding='utf-8'))
    edition=json.loads((ROOT/'data/editions/registry.json').read_text(encoding='utf-8'))
    entries=[]
    for identifier,signed,effective,canons,url,description in REVIEWED:
        source=manifest[url]
        verify_source(identifier,url,source,offline)
        edition_meta=edition['instruments'].get(identifier,{})
        if edition_meta and edition_meta['effective_date'] != effective:
            raise ValueError(f'Ledger and edition dates disagree: {identifier}')
        entries.append({'id':identifier,'source_url':url,'source_sha256':source['sha256'],
                        'signed_date':signed,'promulgation_date':edition_meta.get('promulgation_date'),
                        'publication_date':edition_meta.get('promulgation_date'),
                        'effective_date':effective,
                        'effective_date_basis':edition_meta.get('date_basis','unverified_or_not_registered'),
                        'affected_cic_canons':canons,
                        'affected_subdivisions_status':'instrument reviewed at article level; precise replacement mapping remains provision-specific',
                        'registered_version_ids':[v['id'] for v in edition['versions'] if v['instrument_id']==identifier],
                        'transitional_provisions':'not_collated' if identifier != 'mitis_iudex_2015' else 'canon_1679_sentence_publication_transition_needs_separate_review',
                        'evidence_summary':description,'review_status':'affected_canons_checked_against_instrument',
                        'law_in_force_certified':False})
    nontextual=json.loads((ROOT/'data/amendments/nontextual_effects.json').read_text(encoding='utf-8'))['effects']
    for effect in nontextual:
        source = {'sha256': effect['source_sha256']}
        if effect.get('audit_evidence_path'):
            source['audit_evidence_path'] = effect['audit_evidence_path']
        verify_source(effect['id'], effect['source_url'], source, offline)
        verify_nontextual_source_witnesses(effect, offline)
    # The index is discovery, not proof that each link changes a CIC canon.
    aliases={'recognitum':'recognitum_2022','competentias':'competentias_2022',
             'spiritus domini':'spiritus_domini_2021','authenticum charismatis':'authenticum_charismatis_2020',
             'de concordia':'de_concordia_2016','mitis iudex':'mitis_iudex_2015',
             'omnium in mentem':'omnium_in_mentem_2009','ad tuendam fidem':'ad_tuendam_fidem_1998'}
    mapped=[];unreviewed=[]
    for r in discovery:
        match=next((identifier for phrase,identifier in aliases.items() if phrase in r['label'].lower()),None)
        if match: mapped.append({'url':r['url'],'instrument_id':match,'status':'language_or_redirect_link_to_reviewed_instrument'})
        else: unreviewed.append({'label':r['label'],'url':r['url'],'status':'discovered_not_mapped_or_applied'})
    out={'schema_version':1,'target_date':'2026-12-12','snapshot_verified':False,
         'discovery_source':'Vatican English Code index, data/amendments/index.json',
         'discovered_links':len(discovery),'mapped_index_links':mapped,'reviewed_instruments':entries,
         'reviewed_nontextual_effects':nontextual,
         'unreviewed_index_links':unreviewed,
         'completeness':'unverified; index is not an exhaustive amendment register',
         'selection_rule':'No automatic consolidated text or legislative precedence is asserted.'}
    OUT.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    return {'reviewed':len(entries),'nontextual_effects':len(nontextual),
            'affected_canon_ids':len(set(n for e in entries+nontextual for n in e['affected_cic_canons'])),
            'unreviewed_index_links':len(unreviewed)}

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--offline',action='store_true')
    print(json.dumps(build(parser.parse_args().offline),indent=2))
