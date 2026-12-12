"""Preliminary source-version triage for mapped provisions; no semantic certification."""
from __future__ import annotations

import json
import hashlib
from collections import Counter, defaultdict
from pathlib import Path

from edition_registry import normalize, split_registered_witness

ROOT = Path(__file__).resolve().parents[1]


def load(path: str):
    return json.loads((ROOT / path).read_text(encoding='utf-8'))


def comparable(value: str | None) -> str | None:
    return normalize(value).lstrip('. ') if value is not None else None


MARRIAGE_DISCREPANCIES = {
    (1672, 'main'): 'leading_parser_punctuation',
    (1679, 'main'): 'historical_english_page_wording',
    (1681, 'main'): 'historical_english_page_wording',
    (1682, 'p1'): 'historical_english_page_wording',
    (1682, 'p2'): 'historical_english_page_wording',
    (1683, 'main'): 'leading_parser_punctuation',
    (1685, 'main'): 'historical_english_page_wording',
    (1686, 'main'): 'historical_english_page_wording',
    (1688, 'main'): 'leading_parser_punctuation',
    (1690, 'main'): 'leading_parser_punctuation',
}


def build() -> dict:
    inventory = {int(c['id']): c for c in load('data/processed/reconciled-candidate-inventory.json')['canons']}
    mappings = {(r['canon'], r['provision']): r for r in load('review/provision-ledger.json')}
    ledger = load('data/amendments/ledger.json')
    instruments = ledger['reviewed_instruments'] + ledger.get('reviewed_nontextual_effects', [])
    affected = defaultdict(list)
    for instrument in instruments:
        for canon in instrument['affected_cic_canons']:
            affected[canon].append(instrument['id'])
    versions = defaultdict(list)
    for version in load('data/processed/provision_versions.json'):
        versions[version['target']['canon']].append(version)
    rows = []
    backlog = []
    discrepancies = []
    for canon in sorted(affected):
        candidate = {p['id']: p for p in inventory[canon]['clauses']}
        whole = [v for v in versions[canon] if v['target']['paragraph'] is None]
        registered = {}
        if whole:
            # Multiple whole-canon instruments require explicit chronology; a date
            # alone cannot choose between them.
            selected = whole[0] if len(whole) == 1 else None
            if selected:
                for witness in selected['witnesses']:
                    for provision in split_registered_witness(witness['text'], canon, witness['language']):
                        registered.setdefault(provision['id'], {})[witness['language']] = provision['text']
        for provision in sorted(set(candidate) | set(registered)):
            old = candidate.get(provision)
            new = registered.get(provision)
            if old is None:
                category = 'missing_candidate_mapping'
            elif new is None:
                category = ('requires_revision_or_deletion' if whole and len(whole) == 1
                            else 'unresolved_source_or_version_identity')
            else:
                matches = {language: comparable(old.get('latin_text' if language == 'la' else 'english_text'))
                           == comparable(new.get(language)) for language in ('la', 'en') if new.get(language)}
                if matches and all(matches.values()):
                    category = 'corresponds_to_registered_replacement_text'
                elif any(matches.values()):
                    category = 'language_or_extraction_discrepancy'
                else:
                    category = 'unresolved_source_or_version_identity'
            mapping = mappings.get((canon, provision))
            row = {'canon': canon, 'provision': provision, 'category': category,
                   'instrument_ids': affected[canon],
                   'registered_version_id': whole[0]['id'] if len(whole) == 1 else None,
                   'candidate_rule_names': mapping['candidate_rules'] if mapping else [],
                   'candidate_text_present': old is not None,
                   'registered_text_present': new is not None,
                   'legal_or_mathematical_certification': False}
            rows.append(row)
            if category != 'corresponds_to_registered_replacement_text' and row['candidate_rule_names']:
                backlog.append({k: row[k] for k in ('canon', 'provision', 'category',
                                                     'instrument_ids', 'registered_version_id',
                                                     'candidate_rule_names')})
            if old is not None and new is not None:
                for language, field in (('la', 'latin_text'), ('en', 'english_text')):
                    candidate_text = old.get(field)
                    legislative_text = new.get(language)
                    if legislative_text is None or candidate_text == legislative_text:
                        continue
                    classification = MARRIAGE_DISCREPANCIES.get((canon, provision)) if language == 'en' else None
                    if classification is None:
                        classification = ('normalization_or_parser_difference'
                                          if comparable(candidate_text) == comparable(legislative_text)
                                          else 'unresolved_text_or_version_difference')
                    discrepancies.append({
                        'canon': canon, 'provision': provision, 'language': language,
                        'registered_version_id': row['registered_version_id'],
                        'classification': classification,
                        'candidate_sha256': hashlib.sha256((candidate_text or '').encode()).hexdigest(),
                        'registered_sha256': hashlib.sha256(legislative_text.encode()).hexdigest(),
                        'candidate_excerpt': (candidate_text or '')[:240],
                        'registered_excerpt': legislative_text[:240],
                        'requires_human_collation': classification == 'unresolved_text_or_version_difference'})
    output = {'schema_version': 1, 'snapshot_verified': False,
              'scope': 'registered amendment witnesses and candidate provision text; semantic rules not certified',
              'affected_canons': len(affected), 'rows': rows,
              'category_counts': dict(sorted(Counter(r['category'] for r in rows).items())),
              'semantic_review_backlog': backlog,
              'suspected_outdated_mapping_count': sum(r['category'] == 'requires_revision_or_deletion'
                                                      for r in backlog),
              'limitations': ['A text mismatch alone does not prove a mathematical rule is outdated.',
                              'No replacement witness is registered for many affected canons.',
                              'PDF text extraction can introduce spaces within words.']}
    path = ROOT / 'review/legislative-mapping-triage.json'
    path.write_text(json.dumps(output, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    (ROOT / 'review/legislative-source-discrepancies.json').write_text(
        json.dumps({'schema_version': 1, 'discrepancies': discrepancies},
                   ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    return {k: output[k] for k in ('affected_canons', 'category_counts', 'suspected_outdated_mapping_count')}


if __name__ == '__main__':
    print(json.dumps(build(), indent=2))
