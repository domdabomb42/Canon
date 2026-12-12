import Std

namespace CanonLaw.BookII.Canon331

/- Canon 331: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Office entails universal ordinary jurisdiction. -/
def ordinaryUniversalPower (holdsRomanPontificate : Bool) : Bool :=
  holdsRomanPontificate

/-- Papal headship and universal pastoral office distinct from exercise of individual acts. -/
def papalCollegeHeadClassification (holdsRomanPontificate : Bool) : Bool :=
  holdsRomanPontificate

end CanonLaw.BookII.Canon331
