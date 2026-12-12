import hashlib
import json
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


class ScopeSemanticsTests(unittest.TestCase):
    def test_independent_scope_and_preservation_scenarios(self):
        result = subprocess.run(
            ['lake', 'env', 'lean', 'tests/fixtures/scope_semantics.lean'],
            cwd=ROOT, capture_output=True, text=True, encoding='utf-8')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_registered_latin_fingerprints_match_selected_witness(self):
        corpus = json.loads((ROOT/'data/processed/corpus.json').read_text(encoding='utf-8'))
        registry = json.loads((ROOT/'data/formalization_registry.json').read_text(encoding='utf-8'))
        canons = {c['id']: c for c in corpus['canons']}
        for fragment in registry['fragments']:
            if 'latin_sha256' not in fragment:
                continue
            clause = next(q for q in canons[fragment['canon']]['clauses']
                          if q['id'] == fragment['source_provision'])
            with self.subTest(fragment=fragment['id']):
                self.assertEqual(hashlib.sha256(clause['latin_text'].encode()).hexdigest(),
                                 fragment['latin_sha256'])
