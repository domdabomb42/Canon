import Std

namespace CanonLaw.BookV.Canon1260

/- Canon 1260: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Innate right to require necessary support from faithful. -/
def churchDemandRight (necessaryForProperPurposes : Bool) : Bool :=
  necessaryForProperPurposes

end CanonLaw.BookV.Canon1260
