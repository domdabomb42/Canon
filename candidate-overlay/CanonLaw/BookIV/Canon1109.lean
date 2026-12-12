import Std

namespace CanonLaw.BookIV.Canon1109

/- Canon 1109: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Office faculty conditions, Eastern wording amendments separately reviewed. -/
def territorialOfficeAssistanceGate (localOrdinaryOrPastor : Bool) (withinTerritory : Bool) (noApplicableCensureOrSuspension : Bool) (latinParty : Bool) : Bool :=
  (localOrdinaryOrPastor && withinTerritory && noApplicableCensureOrSuspension && latinParty)

/-- Sufficient local test: fixing latinParty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem territorialOfficeAssistanceGate_blocked (localOrdinaryOrPastor : Bool) (withinTerritory : Bool) (noApplicableCensureOrSuspension : Bool) :
    territorialOfficeAssistanceGate localOrdinaryOrPastor withinTerritory noApplicableCensureOrSuspension false = false := by
  cases localOrdinaryOrPastor <;> cases withinTerritory <;> cases noApplicableCensureOrSuspension <;> decide

/-- main: Office faculty for subjects and non-subjects; 1108p3 remains separate. -/
def territorialOfficeSubjectOrLatinGate (ordinaryOrPastor : Bool) (withinTerritory : Bool) (notDisqualifiedBySentenceOrDecree : Bool) (ownSubjects : Bool) (atLeastOneLatinEnrolled : Bool) : Bool :=
  (ordinaryOrPastor && withinTerritory && notDisqualifiedBySentenceOrDecree && (ownSubjects || atLeastOneLatinEnrolled))

/-- Sufficient local test: fixing notDisqualifiedBySentenceOrDecree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem territorialOfficeSubjectOrLatinGate_blocked (ordinaryOrPastor : Bool) (withinTerritory : Bool) (ownSubjects : Bool) (atLeastOneLatinEnrolled : Bool) :
    territorialOfficeSubjectOrLatinGate ordinaryOrPastor withinTerritory false ownSubjects atLeastOneLatinEnrolled = false := by
  cases ordinaryOrPastor <;> cases withinTerritory <;> cases ownSubjects <;> cases atLeastOneLatinEnrolled <;> decide

end CanonLaw.BookIV.Canon1109
