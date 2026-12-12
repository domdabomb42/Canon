import Std

namespace CanonLaw.BookII.Canon735

/- Canon 735: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: cc.642–645 admission conditions. -/
def admissionRulesApply (apostolicSocietyCandidate : Bool) : Bool :=
  apostolicSocietyCandidate

/-- [p1] Admission, probation, incorporation and formation under proper law. -/
def societyProperLawAdmissionNormDuty (societyOfApostolicLife : Bool) : Bool :=
  societyOfApostolicLife

/-- [p3] Proper law sets doctrinal, spiritual and apostolic formation suited to mission. -/
def societyFormationAdaptationDuty (societyOfApostolicLife : Bool) : Bool :=
  societyOfApostolicLife

end CanonLaw.BookII.Canon735
