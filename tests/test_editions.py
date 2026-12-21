"""Independent source boundaries, date boundaries, and adversarial version histories."""
import copy
import hashlib
import json
import sys
import unittest
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tools'))
from edition_registry import reconstruct, resolve, validate_history, split_registered_witness

TARGET = {'code': 'CIC', 'canon': 700, 'paragraph': None, 'item': None}

def version(identifier, start, supersedes=(), target=None):
    return {'id': identifier, 'target': target or TARGET, 'effective_date': start,
            'supersedes': list(supersedes)}

class EditionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = json.loads((ROOT/'data/editions/registry.json').read_text(encoding='utf-8'))
        cls.records, cls.local = reconstruct(cls.registry)
        cls.cases = json.loads((ROOT/'tests/fixtures/version_cases.json').read_text(encoding='utf-8'))['cases']

    def test_primary_witnesses_and_no_invented_translation(self):
        self.assertEqual(len({v['id'] for v in self.records}), len(self.records))
        self.assertGreaterEqual(len(self.records), 17)
        by_id = {v['id']: v for v in self.local}
        old = by_id['CIC:700:whole:competentias_2022']
        new = by_id['CIC:700:whole:expedit_2023']
        self.assertIn('intra decem dies', old['witnesses'][0]['text'])
        self.assertIn('ten days', old['witnesses'][1]['text'])
        self.assertIn('intra triginta dies', new['witnesses'][0]['text'])
        self.assertEqual([w['language'] for w in new['witnesses']], ['la'])
        self.assertEqual(new['supersedes'], [old['id']])
        self.assertEqual(by_id['CIC:695:p1:recognitum_2022']['effective_date'], '2022-04-26')

    def test_mitis_iudex_registered_replacements(self):
        by_id = {v['id']: v for v in self.local}
        expected = {
            1675: 'irreparably failed',
            1677: 'defender of the bond',
            1684: 'libellus introducing the briefer process'
        }
        for n, phrase in expected.items():
            identifier = f'CIC:{n}:whole:mitis_iudex_2015'
            record = by_id[identifier]
            self.assertEqual(record['effective_date'], '2015-12-08')
            self.assertEqual(
                [w['language'] for w in record['witnesses']], ['la', 'en']
            )
            self.assertIn(phrase, record['witnesses'][1]['text'])
            self.assertFalse(record['earlier_history_complete'])
            before = resolve(self.records, record['target'], date(2015,12,7))
            after = resolve(self.records, record['target'], date(2015,12,8))
            self.assertIsNone(before['selected_version'])
            self.assertEqual(after['selected_version'], identifier)
            self.assertFalse(after['law_in_force_certified'])

    def test_1998_c1371_republished_version_and_unknown_effective_date(self):
        previous = next(v for v in self.local if v["id"] == "CIC:1371:whole:ad_tuendam_fidem_1998")
        revision = next(v for v in self.local if v["id"] == "CIC:1371:whole:pascite_gregem_dei_2021")
        self.assertIsNone(previous["effective_date"])
        self.assertFalse(previous["earlier_history_complete"])
        self.assertEqual(revision["supersedes"], [previous["id"]])
        self.assertEqual(revision["target_key"], previous["target_key"])
        self.assertEqual([w["language"] for w in previous["witnesses"]], ["la", "en"])
        by_lang = {w["language"]: w for w in previous["witnesses"]}
        self.assertEqual(by_lang["la"]["text_sha256"], "0a5c5ea0c5f81d3bdf46a6222b5ed00fdf064b5b5a836501e289cdfff647f67a")
        self.assertEqual(by_lang["en"]["text_sha256"], "9327997ef2c64b47a85ec5268ccf1a6c24335a53c7a7a37d57e4096d920b3b90")
        self.assertEqual([part["id"] for part in split_registered_witness(by_lang["la"]["text"], 1371, "la")],
                         ["main", "maini1", "maini2"])
        for day in (date(1998, 9, 30), date(1998, 10, 1), date(2021, 12, 8)):
            query = resolve(self.records, previous["target"], day)
            self.assertEqual(query["status"], "undetermined_effective_date")
            self.assertIsNone(query["selected_version"])
            self.assertFalse(query["law_in_force_certified"])
        tampered = copy.deepcopy(self.registry)
        alteration = next(v for v in tampered["versions"] if v["id"] == previous["id"])
        alteration["witnesses"][0]["slices"][1]["start"] += 1
        with self.assertRaisesRegex(ValueError, "Evidence span differs"):
            reconstruct(tampered)

    def test_1998_c1371_effective_date_evidence_is_not_a_certified_date(self):
        evidence_path = ROOT/'review/audit/comprehensive-semantic/worker-3/1998-c1371n1-source-registration-resolution.json'
        report = json.loads(evidence_path.read_text(encoding='utf-8'))
        date_evidence = report['effective_date_evidence']
        self.assertEqual(date_evidence['printed_AAS_issue_date'], '1998-07-01')
        self.assertEqual(date_evidence['nominal_three_calendar_month_anniversary'], '1998-10-01')
        self.assertFalse(date_evidence['express_special_vacatio_found'])
        self.assertIsNone(date_evidence['registered_effective_date'])
        self.assertFalse(date_evidence['law_in_force_certified'])
        self.assertIn('ex natura rei', date_evidence['blocked_classification'])
        self.assertIn('c203', date_evidence['conditional_computation'])
        registered = self.registry['instruments']['ad_tuendam_fidem_1998']
        self.assertIsNone(registered['effective_date'])
        self.assertFalse(registered['date_review']['candidate_date_certified'])
        self.assertEqual(date_evidence['promulgation_witness']['source_sha256'],
                         registered['date_review']['source_sha256'])
        english = report['source_registry_and_corpus']['changed_n1_english_witness']
        self.assertEqual(english['text'].count(chr(167)), 2)
        self.assertNotIn(chr(65533), english['text'])
        self.assertEqual(hashlib.sha256(english['text'].encode('utf-8')).hexdigest(),
                         english['text_sha256'])

    def test_complete_book_vi_pdf_witness_boundaries(self):
        book = [v for v in self.local if v['instrument_id'] == 'pascite_gregem_dei_2021']
        self.assertEqual([v['target']['canon'] for v in book], list(range(1311, 1400)))
        for record in book:
            self.assertEqual([w['language'] for w in record['witnesses']], ['la', 'en'])
            self.assertEqual(record['effective_date'], '2021-12-08')
            self.assertFalse(record['earlier_history_complete'])
            for witness in record['witnesses']:
                self.assertTrue(witness['text'].strip().endswith('.'))
                self.assertNotRegex(witness['text'], r'\bCan\.\s*13\d\d')
                self.assertNotRegex(witness['text'], r'\b(TITULUS|CAPUT|TITLE|CHAPTER)\b')
            identifiers = [{part['id'] for part in split_registered_witness(w['text'],
                           record['target']['canon'], w['language'])} for w in record['witnesses']]
            self.assertEqual(*identifiers)
        self.assertIn('Nativum et proprium', book[0]['witnesses'][0]['text'])
        self.assertIn('scandals be prevented or repaired', book[-1]['witnesses'][1]['text'])
        before = resolve(self.records, book[0]['target'], date(2021, 12, 7))
        after = resolve(self.records, book[0]['target'], date(2021, 12, 8))
        self.assertIsNone(before['selected_version'])
        self.assertEqual(after['selected_version'], book[0]['id'])
        self.assertFalse(after['law_in_force_certified'])
        c1339 = next(v for v in book if v['target']['canon'] == 1339)
        self.assertIn('curia § 4.', c1339['witnesses'][1]['text'])
        self.assertIn('p4', {part['id'] for part in
                            split_registered_witness(c1339['witnesses'][1]['text'], 1339, 'en')})

    def test_minor_replacements_and_missing_english_translation(self):
        by_id = {v['id']: v for v in self.local}
        for canon in (694, 729):
            row = by_id[f'CIC:{canon}:whole:communis_vita_2019']
            self.assertEqual(row['effective_date'], '2019-04-10')
            self.assertEqual([w['language'] for w in row['witnesses']], ['la', 'en'])
        row = by_id['CIC:579:whole:authenticum_charismatis_2020']
        self.assertEqual(row['effective_date'], '2020-11-10')
        self.assertEqual([w['language'] for w in row['witnesses']], ['la'])
        self.assertIn('praevia licentia Sedis Apostolicae', row['witnesses'][0]['text'])
        self.assertIsNone(resolve(self.records, row['target'], date(2020, 11, 9))['selected_version'])
        self.assertEqual(resolve(self.records, row['target'], date(2020, 11, 10))['selected_version'], row['id'])

    def test_nontextual_rescripts_are_not_replacement_versions(self):
        ledger = json.loads((ROOT/'data/amendments/ledger.json').read_text(encoding='utf-8'))
        effects = ledger['reviewed_nontextual_effects']
        self.assertEqual({x['id'] for x in effects}, {'rescript_588_2022', 'rescript_699_2026'})
        for effect in effects:
            raw = (ROOT/effect['cache_path']).read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), effect['source_sha256'])
            self.assertIsNone(effect['effective_date'])
            self.assertFalse(any(v['instrument_id'] == effect['id'] for v in self.records))

    def test_rescript_699_supplementary_witnesses_and_candidate_date(self):
        from build_ledger import verify_nontextual_source_witnesses
        effects = json.loads((ROOT/'data/amendments/nontextual_effects.json').read_text(encoding='utf-8'))['effects']
        effect = next(effect for effect in effects if effect['id'] == 'rescript_699_2026')
        self.assertTrue(verify_nontextual_source_witnesses(effect))
        self.assertEqual(effect['publication_date'], '2026-05-28')
        self.assertEqual(effect['candidate_effective_date'], '2026-05-28')
        self.assertIsNone(effect['effective_date'])
        self.assertFalse(effect['law_in_force_certified'])
        self.assertEqual({w['role'] for w in effect['source_witnesses']},
                         {'Latin original', 'English translation', 'official newspaper publication'})
        altered = json.loads(json.dumps(effect))
        altered['source_witnesses'][0]['slices'][0]['start'] += 1
        with self.assertRaises(ValueError):
            verify_nontextual_source_witnesses(altered)

    def test_marriage_discrepancy_categories_are_stable(self):
        data = json.loads((ROOT/'review/legislative-source-discrepancies.json').read_text(encoding='utf-8'))
        english = {(x['canon'], x['provision']): x['classification']
                   for x in data['discrepancies']
                   if 1671 <= x['canon'] <= 1691 and x['language'] == 'en'}
        self.assertEqual(len(english), 10)
        self.assertEqual(sum(x == 'leading_parser_punctuation' for x in english.values()), 4)
        self.assertEqual(sum(x == 'historical_english_page_wording' for x in english.values()), 6)

    def test_reconciled_inventory_has_version_comparison_provenance(self):
        inventory = json.loads((ROOT/'data/processed/reconciled-candidate-inventory.json').read_text(encoding='utf-8'))
        by_canon = {int(c['id']): c for c in inventory['canons']}
        for canon in range(1311, 1400):
            for clause in by_canon[canon]['clauses']:
                comparison = clause['registered_version_comparison']
                self.assertEqual(comparison['version_id'],
                                 f'CIC:{canon}:whole:pascite_gregem_dei_2021')
                self.assertFalse(comparison['legal_or_semantic_certification'])
        marriage = by_canon[1679]['clauses'][0]['registered_version_comparison']
        self.assertTrue(marriage['languages']['la']['candidate_matches_after_normalization'])
        self.assertFalse(marriage['languages']['en']['candidate_matches_after_normalization'])

    def test_magnum_principium_source_and_effective_date(self):
        record = next(v for v in self.local if v['id']=='CIC:838:whole:magnum_principium_2017')
        self.assertEqual(record['effective_date'],'2017-10-01')
        self.assertEqual([w['language'] for w in record['witnesses']],['la','en'])
        self.assertIn('recognoscere',record['witnesses'][0]['text'])
        self.assertIn('post confirmationem',record['witnesses'][0]['text'])
        self.assertIn('confirmation of the Apostolic See',record['witnesses'][1]['text'])
        self.assertFalse(record['earlier_history_complete'])

    def test_independent_recorded_date_boundaries(self):
        for case in self.cases:
            target = {k: case[k] for k in ('code', 'canon', 'paragraph')}; target['item'] = None
            result = resolve(self.records, target, date.fromisoformat(case['day']))
            self.assertEqual(result['selected_version'], case['selected'], case['name'])
            self.assertEqual(result['status'], case['status'], case['name'])
            self.assertFalse(result['law_in_force_certified'])
            self.assertFalse(result['history_complete'])

    def test_later_date_alone_cannot_resolve_competing_versions(self):
        history = [version('a', '2020-01-01'), version('b', '2021-01-01')]
        result = resolve(history, TARGET, date(2022, 1, 1))
        self.assertEqual(result['status'], 'ambiguous_recorded_versions')
        self.assertIsNone(result['selected_version'])
        history[1]['supersedes'] = ['a']
        self.assertEqual(resolve(history, TARGET, date(2022, 1, 1))['selected_version'], 'b')

    def test_unknown_date_blocks_default_selection(self):
        history = [version('known', '2020-01-01'), version('unknown', None)]
        self.assertEqual(resolve(history, TARGET, date(2022, 1, 1))['status'], 'undetermined_effective_date')
        history[1]['target'] = {**TARGET, 'code': 'CCEO'}
        self.assertEqual(resolve(history, TARGET, date(2022, 1, 1))['selected_version'], 'known')

    def test_transitive_replacement_and_order_independence(self):
        history = [version('a', '2020-01-01'), version('b', '2021-01-01', ['a']),
                   version('c', '2022-01-01', ['b'])]
        self.assertEqual(validate_history(history)[2]['supersedes_closure'], ['a', 'b'])
        for order in (history, list(reversed(history)), [history[1], history[2], history[0]]):
            self.assertEqual(resolve(order, TARGET, date(2022, 1, 1))['selected_version'], 'c')

    def test_invalid_histories_fail_instead_of_selecting(self):
        histories = [
            [version('a', None, ['absent'])],
            [version('a', None), version('a', None)],
            [version('a', None, ['b']), version('b', None, ['a'])],
            [version('a', '2022-01-01'), version('b', '2021-01-01', ['a'])],
            [version('a', '2020-01-01'), version('b', '2021-01-01', ['a'], {**TARGET, 'code':'CCEO'})],
            [version('a', '2021-02-29')],
        ]
        for history in histories:
            with self.assertRaises(ValueError): validate_history(history)

    def test_mutated_evidence_and_unsupported_dates_are_rejected(self):
        registry = copy.deepcopy(self.registry)
        registry['versions'][0]['witnesses'][0]['slices'][0]['start'] += 1
        with self.assertRaisesRegex(ValueError, 'reviewed hash'): reconstruct(registry)
        registry = copy.deepcopy(self.registry)
        registry['instruments']['recognitum_2022']['effective_date'] = '2022-04-25'
        with self.assertRaisesRegex(ValueError, 'disagree'): reconstruct(registry)
        registry = copy.deepcopy(self.registry)
        next(v for v in registry['versions'] if v['id']=='CIC:700:whole:expedit_2023').pop('replacement_evidence')
        with self.assertRaisesRegex(ValueError, 'lacks primary evidence'): reconstruct(registry)

    def test_selected_web_witnesses_match_different_recorded_versions(self):
        output = json.loads((ROOT/'results/provision_versions.json').read_text(encoding='utf-8'))
        matches = {a['page_language']: a['matches'] for a in output['selected_page_alignments']
                   if a['target_key'] == 'CIC:700:whole:all'}
        self.assertEqual(matches['latin'], [{'version_id':'CIC:700:whole:expedit_2023','witness_language':'la'}])
        self.assertEqual(matches['english'], [{'version_id':'CIC:700:whole:competentias_2022','witness_language':'en'}])
        self.assertEqual(next(a['status'] for a in output['selected_page_alignments']
                              if a['target_key']=='CIC:700:whole:all' and a['page_language']=='latin'),
                         'terminal_period_difference')

if __name__ == '__main__': unittest.main()
