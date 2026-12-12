"""Reconstruct pinned provision witnesses and select within a recorded history.

Selection only uses explicit replacement links. It never certifies legal force.
Full text is written only to the ignored local processed witness file.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import re
from datetime import date
from pathlib import Path
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / 'data/editions/registry.json'

def digest(text: str) -> str:
    return hashlib.sha256(text.encode('utf-8')).hexdigest()

def normalize(text: str) -> str:
    return re.sub(r'\s+', ' ', text).strip()

def target_key(target: dict) -> str:
    if target['code'] not in {'CIC', 'CCEO'}:
        raise ValueError('Unrecognized code identity')
    if type(target['canon']) is not int or target['canon'] < 1:
        raise ValueError('Invalid canon identifier')
    for field in ('paragraph', 'item'):
        if target.get(field) is not None and (type(target[field]) is not int or target[field] < 1):
            raise ValueError(f'Invalid {field}')
    return ':'.join([target['code'], str(target['canon']),
                     'whole' if target.get('paragraph') is None else 'p'+str(target['paragraph']),
                     'all' if target.get('item') is None else 'i'+str(target['item'])])

def validate_history(records: list[dict]) -> list[dict]:
    """Validate a DAG of same-provision replacements and calculate its closure."""
    by_id = {v['id']: v for v in records}
    if len(by_id) != len(records):
        raise ValueError('Duplicate version ID')
    for v in records:
        target_key(v['target'])
        if v['effective_date'] is not None:
            date.fromisoformat(v['effective_date'])
        if len(set(v['supersedes'])) != len(v['supersedes']):
            raise ValueError('Duplicate replacement link')
        for parent in v['supersedes']:
            if parent not in by_id:
                raise ValueError('Replacement target is absent')
            previous = by_id[parent]
            if target_key(previous['target']) != target_key(v['target']):
                raise ValueError('Replacement crosses provision or code identity')
            if previous['effective_date'] and v['effective_date'] and date.fromisoformat(previous['effective_date']) > date.fromisoformat(v['effective_date']):
                raise ValueError('Replacement predates its predecessor')
    def closure(identifier: str, visiting: set[str]) -> set[str]:
        if identifier in visiting:
            raise ValueError('Replacement cycle')
        parents = set(by_id[identifier]['supersedes'])
        result = set(parents)
        for parent in parents:
            result.update(closure(parent, visiting | {identifier}))
        return result
    return [{**v, 'supersedes_closure': sorted(closure(v['id'], set()))} for v in records]

def resolve(records: list[dict], target: dict, as_of: date) -> dict:
    """Abstain on unknown dates or competing unreplaced versions.

    Even a unique result is only a result within the supplied, incomplete history.
    Later dates by themselves never establish a replacement relationship.
    """
    history = [v for v in validate_history(records) if target_key(v['target']) == target_key(target)]
    unknown = sorted(v['id'] for v in history if v['effective_date'] is None)
    eligible = [v for v in history if v['effective_date'] is not None and date.fromisoformat(v['effective_date']) <= as_of]
    replaced = {p for v in eligible for p in v['supersedes_closure']}
    candidates = sorted(v['id'] for v in eligible if v['id'] not in replaced)
    status = ('unmodeled_provision' if not history else
              'undetermined_effective_date' if unknown else
              'no_dated_version' if not candidates else
              'unique_recorded_version' if len(candidates) == 1 else
              'ambiguous_recorded_versions')
    return {'target': target, 'as_of': as_of.isoformat(), 'status': status,
            'selected_version': candidates[0] if status == 'unique_recorded_version' else None,
            'eligible_versions': sorted(v['id'] for v in eligible), 'candidate_versions': candidates,
            'unknown_date_versions': unknown, 'history_complete': False,
            'law_in_force_certified': False}

def reconstruct(registry: dict) -> tuple[list[dict], list[dict]]:
    """Every extraction and evidence span must match an independently stored hash."""
    paragraphs = {}
    for identifier, source in registry['sources'].items():
        path = ROOT / source['cache_path']
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != source['sha256']:
            raise ValueError(f'Changed source bytes: {identifier}')
        if source.get('format') == 'pdf':
            from io import BytesIO
            from pypdf import PdfReader
            pages = [page.extract_text() for page in PdfReader(BytesIO(raw)).pages]
            if source.get('strip_latin_page_numbers'):
                pages = [re.sub(r'^\s*___\s*\d+\s*', '', page) for page in pages]
            paragraphs[identifier] = [normalize(page) for page in pages]
        else:
            soup = BeautifulSoup(raw.decode(source['encoding']), 'html.parser')
            paragraphs[identifier] = [normalize(p.get_text(' ', strip=True)) for p in soup.select(source.get('block_selector', 'p'))]
    def read_slice(source_id: str, span: dict) -> str:
        text = paragraphs[source_id][span['paragraph_index']]
        if not 0 <= span['start'] < span['end'] <= len(text):
            raise ValueError('Invalid evidence span')
        selected = text[span['start']:span['end']]
        if digest(selected) != span['sha256']:
            raise ValueError('Evidence span differs from reviewed hash')
        return selected
    ledger = {v['id']: v for v in json.loads((ROOT/'data/amendments/ledger.json').read_text(encoding='utf-8'))['reviewed_instruments']}
    for identifier, evidence in registry['instruments'].items():
        if evidence['effective_date'] != ledger[identifier]['effective_date']:
            raise ValueError(f'Ledger and provision date evidence disagree: {identifier}')
        if not evidence['date_evidence']:
            raise ValueError('Effective-date evidence is required, even for an unresolved date')
        for span in evidence['date_evidence']:
            read_slice(span['source_id'], span['slice'])
    metadata = []; local = []
    for version in registry['versions']:
        if version['supersedes'] and not version.get('replacement_evidence'):
            raise ValueError('Replacement relationship lacks primary evidence')
        if version.get('replacement_evidence'):
            e = version['replacement_evidence']; read_slice(e['source_id'], e['slice'])
        texts = []
        for witness in version['witnesses']:
            text = ' '.join(read_slice(witness['source_id'], span) for span in witness['slices'])
            if digest(text) != witness['text_sha256']:
                raise ValueError('Provision differs from reviewed hash')
            texts.append({**witness, 'text': text})
        effective = registry['instruments'][version['instrument_id']]['effective_date']
        row = {**version, 'effective_date': effective,
               'effective_day': date.fromisoformat(effective).toordinal() if effective else None,
               'target_key': target_key(version['target'])}
        metadata.append(row); local.append({**row, 'witnesses': texts})
    return validate_history(metadata), local

def selected_provision(canon: dict, language: str, target: dict) -> str | None:
    edition = canon.get(language)
    if not edition or not edition['text']:
        return None
    if target.get('item') is not None:
        return None
    if target.get('paragraph') is None:
        return normalize(edition['text'])
    from subdivisions import _paragraphs
    text = edition['text']; markers = _paragraphs(text)
    for i, marker in enumerate(markers):
        if int(marker[1]) == target['paragraph']:
            end = markers[i+1].start() if i+1 < len(markers) else len(text)
            return normalize(text[marker.end():end])
    return None


def split_registered_witness(text: str, canon: int, language: str) -> list[dict]:
    """Parse a registered witness while preserving a known PDF punctuation gap.

    The English Book VI PDF omits the period before canon 1339 paragraph 4.
    The temporary period is used only to locate the boundary, then removed.
    The registered witness text and its source hash remain untouched.
    """
    from subdivisions import split_clauses
    if canon == 1339 and language == 'en':
        marker = 'secret archive of the curia § 4.'
        if text.count(marker) != 1:
            raise ValueError('Canon 1339 English PDF boundary changed; review source')
        clauses = split_clauses(text.replace(marker, 'secret archive of the curia. § 4.', 1))
        previous = next(row for row in clauses if row['id'] == 'p3')
        if not previous['text'].endswith('curia.'):
            raise ValueError('Canon 1339 paragraph 3 boundary changed')
        previous['text'] = previous['text'][:-1]
        return clauses
    return split_clauses(text)

def acquire_sources(registry: dict, offline: bool) -> None:
    import requests
    for identifier, source in registry['sources'].items():
        path = ROOT/source['cache_path']
        if path.exists(): continue
        if offline: raise FileNotFoundError(f'Missing locked edition source: {identifier}')
        response = requests.get(source['url'], timeout=45,
                                headers={'User-Agent': 'LeanCanon research corpus builder/0.3'})
        response.raise_for_status()
        if hashlib.sha256(response.content).hexdigest() != source['sha256']:
            raise ValueError(f'Changed source bytes: {identifier}')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(response.content)

def build(as_of: date | None = None, offline: bool = False) -> dict:
    registry = json.loads(REGISTRY.read_text(encoding='utf-8'))
    acquire_sources(registry, offline)
    records, local = reconstruct(registry)
    corpus = json.loads((ROOT/'data/processed/corpus.json').read_text(encoding='utf-8'))
    as_of = as_of or date.fromisoformat(corpus['snapshot_requested'])
    targets = {target_key(v['target']): v['target'] for v in records}
    queries = [resolve(records, targets[k], as_of) for k in sorted(targets)]
    by_canon = {c['id']: c for c in corpus['canons']}
    alignments = []
    for key, target in sorted(targets.items()):
        canon = by_canon.get(str(target['canon'])) if target['code'] == 'CIC' else None
        if canon is None: continue
        for language in ('latin', 'english'):
            text = selected_provision(canon, language, target)
            matches = [{'version_id': v['id'], 'witness_language': w['language']}
                       for v in local if target_key(v['target']) == key for w in v['witnesses']
                       if text is not None and digest(text) == w['text_sha256']]
            match_status = 'exact_normalized_match' if matches else 'no_exact_match' if text else 'unavailable'
            if text and not matches:
                # Some instruments put the final period outside the quotation.
                # Preserve both texts and disclose the typographic difference.
                matches = [{'version_id': v['id'], 'witness_language': w['language']}
                           for v in local if target_key(v['target']) == key for w in v['witnesses']
                           if text.removesuffix('.') == w['text'].removesuffix('.')]
                if matches: match_status = 'terminal_period_difference'
            alignments.append({'target_key': key, 'page_language': language,
                               'text_sha256': digest(text) if text is not None else None,
                               'status': match_status,
                               'matches': matches})
    output = {'schema_version': 1, 'as_of': as_of.isoformat(), 'law_in_force_certified': False,
              'versions': records, 'queries': queries, 'selected_page_alignments': alignments,
              'metrics': {'provision_versions': len(records), 'provision_witnesses': sum(len(v['witnesses']) for v in records),
                          'provision_targets': len(targets), 'canons_with_version_records': len({v['target']['canon'] for v in records}),
                          'explicit_replacement_links': sum(len(v['supersedes']) for v in records),
                          'unique_recorded_selections': sum(q['status'] == 'unique_recorded_version' for q in queries),
                          'unknown_date_targets': sum(q['status'] == 'undetermined_effective_date' for q in queries),
                          'certified_current_provisions': 0}}
    (ROOT/'data/processed/provision_versions.json').write_text(json.dumps(local, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')
    (ROOT/'results/provision_versions.json').write_text(json.dumps(output, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')
    return output

if __name__ == '__main__':
    parser = argparse.ArgumentParser(); parser.add_argument('--as-of', type=date.fromisoformat)
    parser.add_argument('--offline', action='store_true'); args = parser.parse_args()
    result = build(args.as_of, args.offline)
    print(json.dumps(result['metrics'], indent=2))
