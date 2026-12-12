import Std

namespace CanonLaw.BookII.Canon711

/- Canon 711: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Lay or clerical condition not changed by consecration alone. -/
def canonicalConditionUnchanged (secularInstituteConsecration : Bool) : Bool :=
  secularInstituteConsecration

end CanonLaw.BookII.Canon711
