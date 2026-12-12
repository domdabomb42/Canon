import Std

namespace CanonLaw.BookIV.Canon931

/- Canon 931: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Any day/hour except excluded by liturgical norms. -/
def timeGate (notExcludedByLiturgicalNorm : Bool) : Bool :=
  notExcludedByLiturgicalNorm

end CanonLaw.BookIV.Canon931
