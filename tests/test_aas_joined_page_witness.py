import unittest

from tools.aas_joined_page_witness import (
    COORDINATE,
    JOIN_RULE,
    SOURCE_URL,
    digest,
    verify_joined_page_texts,
)


class JoinedAasPageWitnessTests(unittest.TestCase):
    def setUp(self):
        self.pages = {
            184: "before Pro casibus de quibus in §§2, 3 ne ferant, nisi post",
            185: "consultationem cum auctoritate competente. after",
        }
        first = "Pro casibus de quibus in §§2, 3 ne ferant, nisi post"
        second = "consultationem cum auctoritate competente."
        self.clause = first + " " + second
        self.witness = {
            "source_url": SOURCE_URL,
            "coordinate": COORDINATE,
            "join_rule": JOIN_RULE,
            "clause_text_sha256": digest(self.clause),
            "slices": [
                {
                    "coordinate": "normalized_pdf_page_text",
                    "page_zero_based": 184,
                    "start": self.pages[184].index(first),
                    "end": self.pages[184].index(first) + len(first),
                    "page_text_sha256": digest(self.pages[184]),
                    "clause_text_sha256": digest(first),
                    "text": first,
                },
                {
                    "coordinate": "normalized_pdf_page_text",
                    "page_zero_based": 185,
                    "start": self.pages[185].index(second),
                    "end": self.pages[185].index(second) + len(second),
                    "page_text_sha256": digest(self.pages[185]),
                    "clause_text_sha256": digest(second),
                    "text": second,
                },
            ],
        }

    def test_exact_adjacent_slices_verify(self):
        self.assertTrue(verify_joined_page_texts(self.witness, self.clause, self.pages))

    def test_wrong_slice_bytes_fail(self):
        changed = {**self.witness, "slices": [dict(item) for item in self.witness["slices"]]}
        changed["slices"][0]["text"] += " altered"
        self.assertFalse(verify_joined_page_texts(changed, self.clause, self.pages))

    def test_nonadjacent_pages_fail(self):
        changed = {**self.witness, "slices": [dict(item) for item in self.witness["slices"]]}
        changed["slices"][1]["page_zero_based"] = 186
        self.assertFalse(verify_joined_page_texts(changed, self.clause, self.pages))

    def test_reversed_page_order_fails(self):
        changed = {**self.witness, "slices": list(reversed(self.witness["slices"]))}
        self.assertFalse(verify_joined_page_texts(changed, self.clause, self.pages))

    def test_invalid_slice_boundary_fails(self):
        changed = {**self.witness, "slices": [dict(item) for item in self.witness["slices"]]}
        changed["slices"][0]["end"] = len(self.pages[184]) + 1
        self.assertFalse(verify_joined_page_texts(changed, self.clause, self.pages))

    def test_declared_excluded_header_prefix_is_checked(self):
        changed = {**self.witness, "slices": [dict(item) for item in self.witness["slices"]]}
        start = changed["slices"][1]["start"]
        changed["slices"][1]["excluded_page_header"] = self.pages[185][:start]
        self.assertTrue(verify_joined_page_texts(changed, self.clause, self.pages))
        changed["slices"][1]["excluded_page_header"] = "wrong running header"
        self.assertFalse(verify_joined_page_texts(changed, self.clause, self.pages))


if __name__ == "__main__":
    unittest.main()
