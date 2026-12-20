import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "review/audit/comprehensive-semantic"
sys.path.insert(0, str(AUDIT))

from assignment_support import worker_audit_folder


class LiveWorkerSourceTests(unittest.TestCase):
    def test_assigned_worktree_is_preferred_to_stale_central_mirror(self):
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp)
            central = base / "central" / "worker-4"
            live = base / "worker-worktree" / "review/audit/comprehensive-semantic/worker-4"
            central.mkdir(parents=True)
            live.mkdir(parents=True)
            (central / "assessments.jsonl").write_text("central mirror\n", encoding="utf-8")
            (live / "assessments.jsonl").write_text("live receipt\n", encoding="utf-8")
            assignment = {"worker": 4, "worktree": str(base / "worker-worktree")}

            self.assertEqual(worker_audit_folder(base / "central", assignment), live)

    def test_central_mirror_is_used_only_when_live_journal_is_unavailable(self):
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp)
            central = base / "central" / "worker-5"
            central.mkdir(parents=True)
            (central / "assessments.jsonl").write_text("frozen receipt\n", encoding="utf-8")
            assignment = {"worker": 5, "worktree": str(base / "missing-worktree")}

            self.assertEqual(worker_audit_folder(base / "central", assignment), central)

    def test_praedicate_evangelium_primary_capture_hashes_and_span(self):
        record_path = AUDIT / "authoritative-sources/praedicate-evangelium-2022-art124-extension-source.json"
        record = json.loads(record_path.read_text(encoding="utf-8"))
        for field, path_key in (("local_file_sha256", "local_file"),
                                ("official_dicastery_profile_sha256", "official_dicastery_profile_local_file"),
                                ("page_raster_sha256", "page_raster")):
            path = ROOT / record[path_key]
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), record[field])
        span = record["relevant_span"]
        self.assertEqual(hashlib.sha256(span["text"].encode("utf-8")).hexdigest(), span["sha256"])
        self.assertIn("extension of absence and exclaustration beyond the term granted by the supreme Moderators",
                      span["text"])


if __name__ == "__main__":
    unittest.main()
