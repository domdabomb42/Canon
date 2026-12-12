import Std

namespace CanonLaw.BookVI.Canon1381

/- Canon 1381: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Just penalty ground. -/
def prohibitedWorshipOffenceGround (culpableProhibitedReligiousParticipation : Bool) : Bool :=
  culpableProhibitedReligiousParticipation

end CanonLaw.BookVI.Canon1381
