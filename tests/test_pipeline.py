"""Independent structural expectations from the source review and mutation probes."""
import copy
import hashlib
import json
import sys
import unittest
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'tools'))
from ingest import parse_canons, split_clauses, refs, normalize, soup_for
from analyze import analyze
from audit import inspect_source
from versions import candidate_instruments

class PipelineTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus=json.loads((ROOT/'data/processed/corpus.json').read_text(encoding='utf-8'))
        cls.by_id={c['id']:c for c in cls.corpus['canons']}
        cls.fixture=json.loads((ROOT/'tests/fixtures/expected_source.json').read_text(encoding='utf-8'))

    def test_locked_source_bytes_and_exact_canon_ids(self):
        lock=json.loads((ROOT/'data/source_lock.json').read_text(encoding='utf-8'))['sources']
        html_sources={url:entry for url,entry in lock.items() if entry['role'] in {'canon_page','index'}}
        self.assertEqual(len(html_sources),52)
        for url,entry in html_sources.items():
            path=ROOT/'data/raw'/(hashlib.sha256(url.encode()).hexdigest()[:16]+'.html')
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(),entry['sha256'],url)
        aas_url='https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf'
        aas_entry=lock[aas_url]
        self.assertEqual(aas_entry['role'],'promulgated_1983_code_source')
        edition_sources=json.loads((ROOT/'data/editions/registry.json').read_text(encoding='utf-8'))['sources']
        edition_source=edition_sources['cic_1983_promulgated_aas']
        self.assertEqual(edition_source['url'],aas_url)
        self.assertEqual(edition_source['sha256'],aas_entry['sha256'])
        aas_path=ROOT/edition_source['cache_path']
        self.assertEqual(hashlib.sha256(aas_path.read_bytes()).hexdigest(),aas_entry['sha256'])
        self.assertEqual(list(map(int,self.by_id)),list(range(1,1753)))

    def test_all_selected_witnesses_have_source_spans(self):
        manifest={r['url']:r for r in json.loads((ROOT/'data/processed/sources.json').read_text(encoding='utf-8'))}
        bodies={url:normalize(soup_for((ROOT/row['cache']).read_bytes()).get_text(' ',strip=True))
                for url,row in manifest.items()}
        for c in self.corpus['canons']:
            for language in ('latin','english'):
                witness=c[language]
                self.assertTrue(witness['text'],(c['id'],language))
                self.assertIn(witness['url'],manifest)
                body=bodies[witness['url']]
                span=witness['source_span']
                self.assertTrue(0<=span['start']<span['end']<=len(body),(c['id'],language))
                self.assertEqual(witness['variants'][witness['selected_variant']]['source_span'],span)
                self.assertTrue(witness['variants'][witness['selected_variant']]['text'])

    def test_no_empty_or_duplicate_subdivisions(self):
        for c in self.corpus['canons']:
            ids=[q['id'] for q in c['clauses']]
            self.assertEqual(len(ids),len(set(ids)),c['id'])
            self.assertTrue(all(q['text'] for q in c['clauses']),c['id'])

    def test_audit_item_cases_and_terminal_citations(self):
        for number in self.fixture['known_root_or_masculine_item_canons']:
            self.assertTrue(any('i' in q['id'] for q in self.by_id[str(number)]['clauses']),number)
        for number in self.fixture['false_empty_paragraph_canons']:
            self.assertEqual([q['id'] for q in self.by_id[str(number)]['clauses']],['main'],number)
        self.assertEqual([q['id'] for q in split_clauses('Actus firmo praescripto can. 76, § 1.')],['main'])
        self.assertEqual([q['id'] for q in split_clauses('Categories: 1º first; 2º second.')],['main','maini1','maini2'])
        self.assertEqual([q['id'] for q in split_clauses('Categories: 1) first; 2) second.')],['main','maini1','maini2'])

    def test_documented_source_boundaries_and_versions(self):
        c=self.by_id
        self.assertEqual([q['id'] for q in c['111']['clauses']],['p1','p2','p3'])
        self.assertNotIn(self.fixture['key_cases']['111']['english_must_not_contain'],c['111']['english']['text'])
        self.assertIn('ritual Church sui iuris',c['112']['english']['text'])
        self.assertIsNone(next(q['english_text'] for q in c['112']['clauses'] if q['id']=='p3'))
        self.assertEqual([q['id'] for q in c['230']['clauses']],['p1','p2','p3'])
        for term in self.fixture['key_cases']['230']['english_terms']:
            self.assertIn(term,c['230']['english']['text'].lower())
        self.assertEqual(next(q['alignment_status'] for q in c['604']['clauses'] if q['id']=='p3'),'english_only')
        self.assertEqual(c['694']['version_assessment']['relation'],'same_2019_amendment_witness')
        self.assertEqual([q['id'] for q in c['694']['clauses'] if q['id'].startswith('p1i')],['p1i1','p1i2','p1i3'])
        self.assertEqual(next(q['english_language_status'] for q in c['695']['clauses'] if q['id']=='p1'),'latin_in_english_page')
        self.assertIsNotNone(next(q['english_text'] for q in c['695']['clauses'] if q['id']=='p2'))
        self.assertEqual([q['id'] for q in c['699']['clauses']],['p1','p2'])
        self.assertNotIn('Rescriptum',c['699']['latin']['text'])
        self.assertNotIn('Rescriptum',c['699']['english']['text'])
        self.assertIn('triginta',c['700']['latin']['text'])
        self.assertIn('ten days',c['700']['english']['text'])
        self.assertIn('p3',[q['id'] for q in c['721']['clauses']])
        self.assertIn(self.fixture['key_cases']['721']['raw_marker'],c['721']['latin']['raw_selected_text'])
        self.assertIn(self.fixture['key_cases']['721']['corrected_marker'],c['721']['latin']['text'])
        self.assertIn('p2',[q['id'] for q in c['775']['clauses'] if q['english_text']])
        self.assertEqual(c['868']['english_translation_status'],'mixed_or_untranslated_English')
        self.assertIsNone(next(q['english_text'] for q in c['868']['clauses'] if q['id']=='p3'))
        self.assertNotIn(self.fixture['key_cases']['1673']['excluded_heading'],c['1673']['latin']['text'])
        self.assertTrue(c['838']['english']['selected_marked_new'])
        self.assertEqual([q['id'] for q in c['838']['clauses'] if q['english_text']],['p1','p2','p3','p4'])
        self.assertIn('Can. 1362',c['198']['english']['text'])
        self.assertNotIn('TITULUS',c['1752']['latin']['text'])

    def test_raw_page_parser_recovers_ca_112(self):
        c=self.by_id['112'];url=c['english']['url']
        manifest={r['url']:r for r in json.loads((ROOT/'data/processed/sources.json').read_text(encoding='utf-8'))}
        parsed=parse_canons((ROOT/manifest[url]['cache']).read_bytes(),url)
        self.assertIn('112',parsed)
        self.assertTrue(parsed['112']['text'].startswith('§1. After'))
        self.assertNotIn('Ca. 112',parsed['111']['text'])

    def test_original_reference_mutations_and_new_forms(self):
        cases=[('can. 97, § 99',[('97','99',None)]),
               ('cann. 284, 285, §§ 3 et 4, 286, 287, § 2',
                [('284',None,None),('285','3',None),('285','4',None),('286',None,None),('287','2',None)]),
               ('cann. 97 et 9999',[('97',None,None),('9999',None,None)]),
               ('cann. 1-100',[(str(n),None,None) for n in range(1,101)]),
               ('cann. 1331‑1333',[(str(n),None,None) for n in range(1331,1334)]),
               ('can. 1303 § 1, 2°',[('1303','1','2')]),
               ('can. 1041, nn. 2 et 3',[('1041',None,'2'),('1041',None,'3')])]
        for source,expected in cases:
            self.assertEqual([(r['target'],r['paragraph'],r['item']) for r in refs(source)],expected,source)

    def test_missing_reference_detection_and_derived_coverage(self):
        sample=copy.deepcopy(self.corpus)
        sample['canons'][0]['latin']['text']+=' See can. 97, § 99; cann. 97 et 9999; can. 35 § 1.'
        result=analyze(sample)
        edges=[e for e in result['edges'] if e['source']=='1' and e['language']=='latin']
        self.assertIn(('97','missing_paragraph_candidate'),[(e['target'],e['status']) for e in edges])
        self.assertIn(('9999','missing_canon'),[(e['target'],e['status']) for e in edges])
        self.assertIn(('35','missing_paragraph_candidate'),[(e['target'],e['status']) for e in edges])
        sample['canons']=[c for c in sample['canons'] if c['id']!='97']
        self.assertEqual(analyze(sample)['stats']['preliminary_semantic_canons'], analyze(self.corpus)['stats']['preliminary_semantic_canons'] - 1)

    def test_amendment_dates_are_candidates_only(self):
        ledger=json.loads((ROOT/'data/amendments/ledger.json').read_text(encoding='utf-8'))
        self.assertEqual(len(ledger['reviewed_instruments']),13)
        self.assertEqual(len(ledger['mapped_index_links']),ledger['discovered_links'])
        self.assertEqual(ledger['unreviewed_index_links'],[])
        self.assertIn('pascite_gregem_dei_2021',[r['id'] for r in ledger['reviewed_instruments']])
        self.assertIn('magnum_principium_2017',[r['id'] for r in ledger['reviewed_instruments']])
        before=candidate_instruments(700,as_of=__import__('datetime').date(2023,5,6))
        after=candidate_instruments(700,as_of=__import__('datetime').date(2023,5,7))
        self.assertIn('not_yet_effective_by_recorded_date',[r['temporal_status'] for r in before])
        self.assertIn('eligible_by_recorded_date_not_law_in_force_certified',[r['temporal_status'] for r in after])
        self.assertTrue(all(not r['temporal_status']=='law_in_force' for r in after))

    def test_proof_gate_catches_original_bypasses(self):
        self.assertTrue(inspect_source('theorem bogus : False := by\n exact sorry\n'))
        self.assertTrue(inspect_source('private axiom bogus : False\n'))
        self.assertFalse(inspect_source('-- sorry in a comment\ntheorem okay : True := by trivial\n'))
        structural=(ROOT/'CanonLaw/Proofs/Structural.lean').read_text(encoding='utf-8')
        self.assertIn('CanonLaw.BookI.chunk1.toList.map',structural)
        self.assertNotIn('idsChunk1',structural)

if __name__=='__main__':unittest.main()
