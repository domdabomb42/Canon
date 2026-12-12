import Std

namespace CanonLaw.BookII.Canon600

/- Canon 600: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Dependence and limitation according to proper law. -/
def povertyUseConstraint (assumedEvangelicalPoverty : Bool) : Bool :=
  assumedEvangelicalPoverty

end CanonLaw.BookII.Canon600
