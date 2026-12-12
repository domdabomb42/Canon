import Std

namespace CanonLaw.BookI.Canon99

/- Canon 99: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Legal deemed status; no age restriction. -/
def deemedNonSelfResponsible (habitualLackReason : Bool) : Bool :=
  habitualLackReason

/-- Legal assimilation, not equation of age or all legal effects. -/
def assimilatedToInfant (habitualLackReason : Bool) : Bool :=
  habitualLackReason

end CanonLaw.BookI.Canon99
