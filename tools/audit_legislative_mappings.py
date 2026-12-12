"""Preliminary source-version triage for mapped provisions; no semantic certification."""
from __future__ import annotations

import json
import hashlib
import re
import unicodedata
from collections import Counter, defaultdict
from pathlib import Path

from edition_registry import normalize, split_registered_witness

ROOT = Path(__file__).resolve().parents[1]


def load(path: str):
    return json.loads((ROOT / path).read_text(encoding='utf-8'))


def comparable(value: str | None) -> str | None:
    return normalize(value).lstrip('. ') if value is not None else None



def formatting_diagnostic(a, b):
    if a is None or b is None:
        return 'missing_witness'

    if a == b:
        return 'exact_match'

    def normalized(value):
        return normalize(
            unicodedata.normalize('NFC', value)
        )

    x = normalized(a)
    y = normalized(b)

    if x == y:
        return 'unicode_or_whitespace_difference'

    if x.lstrip('. ') == y.lstrip('. '):
        return 'leading_punctuation_difference'

    if x.removesuffix('.') == y.removesuffix('.'):
        return 'terminal_period_difference'

    def compact(value):
        return re.sub(r'\s+', '', value)

    if compact(x) == compact(y):
        return 'spacing_only_pending_visual_collation'

    def dash_normalized(value):
        return value.translate(str.maketrans({
            '\u2010': '-',
            '\u2011': '-',
            '\u2013': '-'
        }))

    if compact(dash_normalized(x)) == compact(dash_normalized(y)):
        return 'dash_typography_pending_collation'

    return 'wording_difference'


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





def formatting_category(diagnostics):
    values = set(diagnostics.values())

    allowed = {
        'exact_match',
        'unicode_or_whitespace_difference',
        'leading_punctuation_difference',
        'terminal_period_difference',
        'spacing_only_pending_visual_collation',
        'dash_typography_pending_collation'
    }

    if not values or not values <= allowed:
        return None

    if values & {
        'spacing_only_pending_visual_collation',
        'dash_typography_pending_collation'
    }:
        return 'formatting_only_pending_visual_collation'

    return 'punctuation_or_unicode_only_difference'


def target_covers_provision(target, provision):
    """Determine the textual scope of a recorded replacement."""
    para = target.get('paragraph')
    item = target.get('item')

    if para is None and item is None:
        return True

    prefix = 'main' if para is None else f'p{para}'

    if item is not None:
        return provision == f'{prefix}i{item}'

    return (
        provision == prefix
        or provision.startswith(prefix + 'i')
    )


def version_provisions(version):
    """Extract only the subdivisions covered by this witness."""
    from subdivisions import split_clauses

    target = version['target']
    canon = target['canon']
    para = target.get('paragraph')
    item = target.get('item')

    output = {}

    for witness in version['witnesses']:
        lang = witness['language']
        text = witness['text']

        if para is None and item is None:
            parts = split_registered_witness(text, canon, lang)

        elif item is not None:
            prefix = 'main' if para is None else f'p{para}'
            parts = [{'id': f'{prefix}i{item}', 'text': text}]

        else:
            prefix = f'p{para}'

            # Registry paragraph witnesses generally omit the
            # paragraph marker. Supply it only for parsing.
            marker = rf'^\s*\u00a7\s*{para}\s*[.:]\s*'
            body = re.sub(marker, '', text, count=1)

            parts = split_clauses(
                f'\u00a7 {para}. ' + body
            )

            if not all(
                q['id'] == prefix or
                q['id'].startswith(prefix + 'i')
                for q in parts
            ):
                raise ValueError(
                    'Unexpected paragraph boundary: ' + version['id']
                )

        for q in parts:
            languages = output.setdefault(q['id'], {})

            if lang in languages:
                raise ValueError(
                    'Duplicate provision witness: ' + version['id']
                )

            languages[lang] = q['text']

    return output


def comparison_versions(versions, queries):
    """Compare recorded witnesses without inventing applicability."""
    grouped = defaultdict(list)

    for v in versions:
        t = v['target']
        key = (
            t['code'], t['canon'],
            t.get('paragraph'), t.get('item')
        )
        grouped[key].append(v)

    output = []

    for key, records in grouped.items():
        query = queries.get(key, {})
        status = query.get('status', 'unresolved')

        selected = [
            v for v in records
            if v['id'] == query.get('selected_version')
        ]

        if status == 'unique_recorded_version' and len(selected) == 1:
            output.append((selected[0], status))
        elif len(records) == 1:
            # Text comparison is possible even with an unknown date.
            output.append((records[0], status))
        else:
            # Do not select between ambiguous replacement histories.
            continue

    return output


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
    queries = {}
    for q in load('results/provision_versions.json')['queries']:
        t = q['target']
        key = (
            t['code'], t['canon'],
            t.get('paragraph'), t.get('item')
        )
        queries[key] = q

    rows = []
    backlog = []
    discrepancies = []
    for canon in sorted(affected):
        candidate = {p['id']: p for p in inventory[canon]['clauses']}
        registered = defaultdict(list)

        for version, status in comparison_versions(
            versions[canon], queries
        ):
            for provision, texts in version_provisions(version).items():
                registered[provision].append(
                    (version, status, texts)
                )

        for provision in sorted(set(candidate) | set(registered)):
            old = candidate.get(provision)
            options = registered.get(provision, [])
            new = None
            version_id = None
            selection_status = 'no_registered_witness_for_provision'
            matches = {}
            diagnostics = {}

            if len(options) == 1:
                version, selection_status, new = options[0]
                version_id = version['id']
            elif len(options) > 1:
                selection_status = 'overlapping_registered_versions'

            if old is None:
                category = 'missing_candidate_mapping'

            elif new is None:
                covering_records = [
                    v for v in versions[canon]
                    if target_covers_provision(
                        v['target'], provision
                    )
                ]

                if not covering_records:
                    category = 'outside_registered_textual_amendment_scope'
                else:
                    category = 'unresolved_source_or_version_identity'

            else:
                matches = {
                    language: comparable(
                        old.get(
                            'latin_text' if language == 'la'
                            else 'english_text'
                        )
                    ) == comparable(new.get(language))
                    for language in ('la', 'en')
                    if new.get(language)
                }

                diagnostics = {
                    language: formatting_diagnostic(
                        old.get(
                            'latin_text' if language == 'la'
                            else 'english_text'
                        ),
                        new.get(language)
                    )
                    for language in ('la', 'en')
                    if new.get(language)
                }

                if matches and all(matches.values()):
                    category = (
                        'corresponds_to_registered_replacement_text'
                        if selection_status == 'unique_recorded_version'
                        else 'registered_text_match_applicability_unresolved'
                    )
                elif formatting_category(diagnostics):
                    category = formatting_category(diagnostics)
                elif any(matches.values()):
                    category = 'language_or_extraction_discrepancy'
                else:
                    category = 'unresolved_source_or_version_identity'

            mapping = mappings.get((canon, provision))
            row = {'canon': canon, 'provision': provision, 'category': category,
                   'instrument_ids': affected[canon],
                   'registered_version_id': version_id,
                   'version_selection_status': selection_status,
                   'within_registered_textual_amendment_scope': any(
                       target_covers_provision(v['target'], provision)
                       for v in versions[canon]
                   ),
                   'legislative_history_complete': False,
                   'language_match_results': matches,
                   'language_formatting_diagnostics': diagnostics,
                   'visual_collation_completed': False,
                   'available_registered_languages': sorted(new or {}),
                   'missing_registered_languages': sorted(
                       {'la', 'en'} - set(new or {})
                   ),
                   'overlapping_version_ids': [
                       v['id'] for v, status, texts in options
                   ] if len(options) > 1 else [],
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
                        'formatting_diagnostic': formatting_diagnostic(
                            candidate_text, legislative_text
                        ),
                        'visual_collation_completed': False,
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
