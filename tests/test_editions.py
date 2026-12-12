"""Independent source boundaries, date boundaries, and adversarial version histories."""
import copy
import json
import sys
import unittest
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tools'))
from edition_registry import reconstruct, resolve, validate_history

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
        self.assertEqual(len(self.records), 17)
        self.assertEqual(sum(len(v['witnesses']) for v in self.records), 29)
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
                [w['language'] for w in record['witnesses']], ['en']
            )
            self.assertIn(phrase, record['witnesses'][0]['text'])
            self.assertFalse(record['earlier_history_complete'])
            before = resolve(self.records, record['target'], date(2015,12,7))
            after = resolve(self.records, record['target'], date(2015,12,8))
            self.assertIsNone(before['selected_version'])
            self.assertEqual(after['selected_version'], identifier)
            self.assertFalse(after['law_in_force_certified'])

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
