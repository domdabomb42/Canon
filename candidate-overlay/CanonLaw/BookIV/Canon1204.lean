import Std

namespace CanonLaw.BookIV.Canon1204

/- Canon 1204: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Use recipient intention in malicious case. -/
def maliciousOathInterpretation (oathTakerMalicious : Bool) : Bool :=
  oathTakerMalicious

end CanonLaw.BookIV.Canon1204
