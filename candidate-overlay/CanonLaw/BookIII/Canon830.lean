import Std

namespace CanonLaw.BookIII.Canon830

/- Canon 830: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: notify author of reasons. -/
def denialReasonsDuty (ordinaryDeniesPublicationPermission : Bool) : Bool :=
  ordinaryDeniesPublicationPermission

/-- [p1] Optional list or commission of competent censors; ordinary retains appointment choice. -/
def censorListOrCommissionCompetence (conference : Bool) : Bool :=
  conference

/-- [p1] Independent right to entrust review to suitable trusted persons. -/
def ordinaryCensorChoiceRight (localOrdinary : Bool) (trustedPerson : Bool) : Bool :=
  (localOrdinary && trustedPerson)

/-- Sufficient local test: fixing trustedPerson = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryCensorChoiceRight_blocked (localOrdinary : Bool) :
    ordinaryCensorChoiceRight localOrdinary false = false := by
  cases localOrdinary <;> decide

/-- [p2] Assess only magisterial doctrine on faith and morals without favoritism. -/
def censorImpartialDoctrineDuty (censor : Bool) : Bool :=
  censor

/-- [p3] Provide written opinion; favorable opinion does not itself grant permission. -/
def censorWrittenOpinionDuty (censor : Bool) : Bool :=
  censor

/-- [p3] Local permission route including recording details; no automatic entitlement from favorable opinion. -/
def ordinaryPublicationPermissionRoute (favorableOpinion : Bool) (ordinaryPrudentApproval : Bool) (nameRecorded : Bool) (timeRecorded : Bool) (placeRecorded : Bool) : Bool :=
  (favorableOpinion && ordinaryPrudentApproval && nameRecorded && timeRecorded && placeRecorded)

/-- Sufficient local test: fixing placeRecorded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryPublicationPermissionRoute_blocked (favorableOpinion : Bool) (ordinaryPrudentApproval : Bool) (nameRecorded : Bool) (timeRecorded : Bool) :
    ordinaryPublicationPermissionRoute favorableOpinion ordinaryPrudentApproval nameRecorded timeRecorded false = false := by
  cases favorableOpinion <;> cases ordinaryPrudentApproval <;> cases nameRecorded <;> cases timeRecorded <;> decide

end CanonLaw.BookIII.Canon830
