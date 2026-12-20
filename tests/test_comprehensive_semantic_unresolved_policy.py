"""Completion gates for the comprehensive semantic audit."""
import sys
import unittest
from pathlib import Path

AUDIT = Path(__file__).resolve().parents[1] / "review/audit/comprehensive-semantic"
sys.path.insert(0, str(AUDIT))
from unresolved_policy import evaluate, fingerprint  # noqa: E402
from review_batch import validate_batch_triage  # noqa: E402


class UnresolvedPolicyTests(unittest.TestCase):
    def setUp(self):
        self.receipt = {"worker": 1, "stable_id": "CIC:4:main@reconciled",
                        "final_severity": "UNRESOLVED", "corrected": True}
        self.key = (1, self.receipt["stable_id"])
        self.integrated = {self.receipt["stable_id"]}

    def check(self, triage, reviews=None):
        return evaluate([self.receipt], self.integrated, triage, reviews)

    def accepted_review(self, issue):
        return {(1, self.receipt["stable_id"], issue["issue_id"]): {
            "decision": "accepted", "proposal_sha256": fingerprint(issue)}}

    def test_legacy_unclassified_unresolved_blocks_completion(self):
        counts, failures = self.check({})
        self.assertEqual(counts["unclassified_residual_provisions"], 1)
        self.assertEqual(len(failures), 1)

    def test_source_blocker_remains_completion_failure(self):
        issue = {"issue_id": "missing-original", "category": "CATEGORY_2",
                 "status": "blocked_source", "specific_reason": "Original Latin witness unavailable",
                 "supporting_evidence": ["archive search record"],
                 "attempted_resolutions": ["checked official archive"]}
        counts, failures = self.check({self.key: {"issues": [issue]}})
        self.assertEqual(counts["CATEGORY_2_blocked_source_issues"], 1)
        self.assertEqual(len(failures), 1)

    def test_canonical_ambiguity_requires_competing_readings_and_independent_review(self):
        issue = {"issue_id": "relative-scope", "category": "CATEGORY_1", "status": "open",
                 "specific_reason": "Relative clause scope", "supporting_evidence": ["Latin text"],
                 "attempted_resolutions": ["compared official text and cross-canons"],
                 "reason_resolution_unjustified": "Both scopes remain defensible",
                 "coordinator_review": "pending"}
        counts, failures = self.check({self.key: {"issues": [issue]}})
        self.assertTrue(failures)
        issue["competing_interpretations"] = ["rights and privileges", "privileges only"]
        issue["coordinator_review"] = "accepted"
        counts, failures = self.check({self.key: {"issues": [issue]}})
        self.assertTrue(failures)  # A worker's own acceptance is not independent.
        counts, failures = self.check({self.key: {"issues": [issue]}}, self.accepted_review(issue))
        self.assertEqual(failures, [])
        self.assertEqual(counts.get("integrated_semantically_verified_provisions", 0), 0)
        review = self.accepted_review(issue)
        issue["specific_reason"] = "Changed scope claim after review"
        _, failures = self.check({self.key: {"issues": [issue]}}, review)
        self.assertTrue(failures)  # Approval cannot be reused for a changed proposal.

    def test_repaired_math_gap_requires_central_reverification(self):
        issue = {"issue_id": "missing-condition", "category": "CATEGORY_3", "status": "resolved",
                 "specific_reason": "Missing predicate", "supporting_evidence": ["counterexample"],
                 "resolution_evidence": "new Lean regression and proof dependency audit",
                 "reverified": True, "coordinator_review": "pending"}
        counts, failures = self.check({self.key: {"issues": [issue]}})
        self.assertEqual(counts["CATEGORY_3_review_pending_issues"], 1)
        self.assertTrue(failures)
        issue["coordinator_review"] = "accepted"
        counts, failures = self.check({self.key: {"issues": [issue]}}, self.accepted_review(issue))
        self.assertEqual(failures, [])
        self.assertEqual(counts["integrated_semantically_verified_provisions"], 1)

    def test_batch_preflight_requires_remediation_or_evidenced_blocker(self):
        row = {"stable_id": self.receipt["stable_id"], "final_severity": "UNRESOLVED"}
        with self.assertRaisesRegex(ValueError, "lacks committed triage"):
            validate_batch_triage([row], 1, "")
        entry = {"worker": 1, "stable_id": row["stable_id"], "issues": [{
            "issue_id": "missing-condition", "category": "CATEGORY_3", "status": "open",
            "specific_reason": "A source condition is absent", "supporting_evidence": ["exact clause"]}]}
        with self.assertRaisesRegex(ValueError, "not remediated"):
            validate_batch_triage([row], 1, __import__("json").dumps(entry))
        entry["issues"][0].update(status="resolved", reverified=True,
                                  resolution_evidence=["compiled negative and boundary fixtures"])
        validate_batch_triage([row], 1, __import__("json").dumps(entry))
        entry["issues"] = []
        with self.assertRaisesRegex(ValueError, "no-open-issue"):
            validate_batch_triage([row], 1, __import__("json").dumps(entry))
        entry.update(assessment_effect="no_open_issue", supporting_evidence=["source and model compared"])
        validate_batch_triage([row], 1, __import__("json").dumps(entry))

    def test_batch_preflight_requires_documented_canonical_alternatives(self):
        row = {"stable_id": self.receipt["stable_id"], "final_severity": "UNRESOLVED"}
        entry = {"worker": 1, "stable_id": row["stable_id"], "issues": [{
            "issue_id": "relative-scope", "category": "CATEGORY_1", "status": "open",
            "specific_reason": "Relative clause antecedent", "supporting_evidence": ["Latin source"],
            "attempted_resolutions": ["checked official source and adjacent canons"],
            "reason_resolution_unjustified": "Both grammatical readings remain available"}]}
        with self.assertRaisesRegex(ValueError, "not remediated"):
            validate_batch_triage([row], 1, __import__("json").dumps(entry))
        entry["issues"][0]["competing_interpretations"] = ["first antecedent", "both antecedents"]
        validate_batch_triage([row], 1, __import__("json").dumps(entry))


if __name__ == "__main__":
    unittest.main()
