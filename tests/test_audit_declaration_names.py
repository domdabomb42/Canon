import unittest

from tools.audit import DECL


class DeclarationNameParserTests(unittest.TestCase):
    def test_explicit_qualified_names_are_not_truncated(self):
        examples = {
            "theorem BaptismalDiscipline.adultRecipient : True := by trivial":
                "BaptismalDiscipline.adultRecipient",
            "theorem BaptismAccessCaseByCanon859.graveAccessTrigger : True := by trivial":
                "BaptismAccessCaseByCanon859.graveAccessTrigger",
            "noncomputable def CanonLaw.Stage4.Foo.case' : Nat := 0":
                "CanonLaw.Stage4.Foo.case'",
        }
        for source, expected in examples.items():
            with self.subTest(source=source):
                match = DECL.match(source)
                self.assertIsNotNone(match)
                self.assertEqual(match.group(2), expected)


if __name__ == "__main__":
    unittest.main()
