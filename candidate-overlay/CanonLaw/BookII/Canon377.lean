import Std

namespace CanonLaw.BookII.Canon377

/- Canon 377: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §5: prohibition on future grants, not historical revocation. -/
def civilGrantProhibited (futureGrant : Bool) (civilAuthority : Bool) (bishopSelectionPrivilege : Bool) : Bool :=
  (futureGrant && civilAuthority && bishopSelectionPrivilege)

/-- Sufficient local test: fixing bishopSelectionPrivilege = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilGrantProhibited_blocked (futureGrant : Bool) (civilAuthority : Bool) :
    civilGrantProhibited futureGrant civilAuthority false = false := by
  cases futureGrant <;> cases civilAuthority <;> decide

/-- [p1] Free appointment or confirmation of legitimate election. -/
def bishopAppointmentCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- [p2] Common secret list at least every three years; individual submission unaffected. -/
def triennialCandidateListDuty (provinceOrConference : Bool) (bishops : Bool) (elapsedYears : Nat) : Bool :=
  (provinceOrConference && bishops && (decide (elapsedYears ≥ 3)))

/-- [p2] Independent right to submit names. -/
def individualCandidateSubmissionRight (bishop : Bool) : Bool :=
  bishop

/-- [p3] Consult prescribed participants and send proposals with own view. -/
def legateCandidateConsultationDuty (diocesanOrCoadjutorAppointment : Bool) (noLegitimateAlternative : Bool) : Bool :=
  (diocesanOrCoadjutorAppointment && noLegitimateAlternative)

/-- Sufficient local test: fixing noLegitimateAlternative = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateCandidateConsultationDuty_blocked (diocesanOrCoadjutorAppointment : Bool) :
    legateCandidateConsultationDuty diocesanOrCoadjutorAppointment false = false := by
  cases diocesanOrCoadjutorAppointment <;> decide

/-- [p3] Individual and secret consultations beyond obligatory ones. -/
def optionalWiderConsultationGate (legate : Bool) (judgesExpedient : Bool) : Bool :=
  (legate && judgesExpedient)

/-- Sufficient local test: fixing judgesExpedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem optionalWiderConsultationGate_blocked (legate : Bool) :
    optionalWiderConsultationGate legate false = false := by
  cases legate <;> decide

/-- [p4] At least three candidates in default procedure. -/
def auxiliaryProposalGate (diocesanBishop : Bool) (judgesAuxiliaryNeeded : Bool) (noAlternativeProvision : Bool) (proposedPriests : Nat) : Bool :=
  (diocesanBishop && judgesAuxiliaryNeeded && noAlternativeProvision && (decide (proposedPriests ≥ 3)))

end CanonLaw.BookII.Canon377
