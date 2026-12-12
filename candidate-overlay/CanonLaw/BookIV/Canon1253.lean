import Std

namespace CanonLaw.BookIV.Canon1253

/- Canon 1253: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1244-1253_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Competence to specify and substitute penitential observance. -/
def conferenceSubstitutionCompetence (bishopsConference : Bool) : Bool :=
  bishopsConference

end CanonLaw.BookIV.Canon1253
