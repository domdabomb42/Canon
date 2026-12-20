import hashlib
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "review/audit/comprehensive-semantic"
sys.path.insert(0, str(AUDIT))
sys.path.insert(0, str(ROOT / "tools"))

from assignment_support import validate_receipt_sequence, workers as active_workers
from unresolved_fields import validate_new


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


class SixWorkerAssignmentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = read(AUDIT / "assignments-v2.json")
        cls.inventory = read(AUDIT / "inventory.json")
        cls.original = read(AUDIT / "assignments.json")

    def test_exactly_3770_unique_identities_and_no_duplicate_ownership(self):
        inventory = [row["stable_id"] for row in self.inventory["provisions"]]
        assigned = [sid for worker in self.manifest["workers"] for sid in worker["provision_ids"]]
        self.assertEqual(len(inventory), 3770)
        self.assertEqual(len(set(inventory)), 3770)
        self.assertEqual(len(assigned), 3770)
        self.assertEqual(len(set(assigned)), 3770)
        self.assertEqual(set(assigned), set(inventory))
        self.assertEqual([row["worker"] for row in self.manifest["workers"]], list(range(1, 7)))

    def test_active_worker_enumeration_and_module_ownership_are_six_worker_safe(self):
        self.assertEqual([row["worker"] for row in active_workers(AUDIT)], list(range(1, 7)))
        allowed = set(range(1, 7))
        for key in ("primary_module_owners", "mapped_module_owners"):
            ownership = self.manifest[key]
            self.assertTrue(ownership)
            self.assertTrue(all(owner in allowed for owner in ownership.values()))
        self.assertTrue(all(owner in allowed for owner in self.manifest["primary_module_owners"].values()))

    def test_assessed_identity_ownership_and_receipt_bytes_are_preserved(self):
        old_owner = {sid: row["worker"] for row in self.original["workers"] for sid in row["provision_ids"]}
        new_owner = {sid: row["worker"] for row in self.manifest["workers"] for sid in row["provision_ids"]}
        for prefix in self.manifest["existing_receipt_prefixes"]:
            worker = prefix["worker"]
            path = Path(self.manifest["workers"][worker - 1]["worktree"]) / (
                f"review/audit/comprehensive-semantic/worker-{worker}/assessments.jsonl")
            raw = path.read_bytes()
            rows = [json.loads(line) for line in path.read_text(encoding="utf-8-sig").splitlines() if line.strip()]
            ids = [row["stable_id"] for row in rows]
            self.assertEqual(hashlib.sha256(raw).hexdigest(), prefix["receipt_sha256"])
            self.assertEqual(ids, prefix["ordered_receipt_ids"])
            self.assertEqual(len(ids), prefix["receipt_count"])
            self.assertEqual(ids, self.original["workers"][worker - 1]["provision_ids"][:len(ids)])
            self.assertTrue(all(new_owner[sid] == old_owner[sid] == worker for sid in ids))

    def test_balanced_remaining_workload_and_untouched_only_transfers(self):
        counts = list(self.manifest["remaining_workload_counts"].values())
        self.assertLessEqual(max(counts) - min(counts), 1)
        self.assertEqual(sum(counts), 3770 - sum(self.manifest["assessed_counts"].values()))
        transferred = set(self.manifest["transferred_untouched_ids"])
        assessed = set(self.manifest["retained_assessed_ids"])
        self.assertFalse(transferred & assessed)
        original_owner = {sid: row["worker"] for row in self.original["workers"] for sid in row["provision_ids"]}
        new_owner = {sid: row["worker"] for row in self.manifest["workers"] for sid in row["provision_ids"]}
        for sid in set(self.inventory_identities()) - transferred:
            self.assertEqual(new_owner[sid], original_owner[sid])
        self.assertEqual(set(self.manifest["workers"][3]["provision_ids"]),
                         set(self.manifest["transferred_untouched_ids"][:473]))

    def inventory_identities(self):
        return (row["stable_id"] for row in self.inventory["provisions"])

    def test_all_existing_integrated_batches_remain_assigned_to_their_owner(self):
        ledger = read(AUDIT / "integration-ledger.json")
        new_owner = {sid: row["worker"] for row in self.manifest["workers"] for sid in row["provision_ids"]}
        for batch in ledger:
            self.assertEqual(batch["status"], "integrated_and_verified")
            for sid in batch["batch_receipt_ids"]:
                self.assertEqual(new_owner[sid], batch["worker"])

    def test_workers_four_to_six_require_complete_unresolved_fields_from_receipt_one(self):
        for worker in (4, 5, 6):
            assignment = self.manifest["workers"][worker - 1]
            self.assertRegex(assignment["starting_commit"], r"^[0-9a-f]{40}$")
            self.assertEqual(assignment["legacy_cutover_ordinal"], 0)
            row = {"final_severity": "UNRESOLVED"}
            with self.subTest(worker=worker), self.assertRaises(ValueError):
                validate_new(row, worker, 1)
            valid = {**row, "stable_id": f"test-{worker}", "specific_reason": "evidence gap",
                     "supporting_evidence": ["source witness checked"], "attempted_repairs": ["retrieval attempted"],
                     "recommended_resolution": "retrieve authoritative witness"}
            validate_new(valid, worker, 1)

    def test_receipt_sequence_validator_rejects_duplicate_missing_reordered_and_unauthorized(self):
        expected = ["a", "b", "c"]
        validate_receipt_sequence(expected, expected, complete=True)
        with self.assertRaises(ValueError):
            validate_receipt_sequence(expected, ["a", "a"])
        with self.assertRaises(ValueError):
            validate_receipt_sequence(expected, ["a", "c"])
        with self.assertRaises(ValueError):
            validate_receipt_sequence(expected, ["a", "b"], complete=True)
        with self.assertRaises(ValueError):
            validate_receipt_sequence(expected, ["b"])
        with self.assertRaises(ValueError):
            validate_receipt_sequence(expected, ["a", "d"])


if __name__ == "__main__":
    unittest.main()
