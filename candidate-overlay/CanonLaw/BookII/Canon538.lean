import Std

namespace CanonLaw.BookII.Canon538

/- Canon 538: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: request does not itself terminate office. -/
def resignationRequested (pastor : Bool) (age : Nat) : Bool :=
  (pastor && (decide (age ≥ 75)))

/-- [p1] Acceptance by bishop required for validity; distinguish papal resignation. -/
def pastorResignationValidityGate (pastor : Bool) (resignationJustCause : Bool) (bishopAccepted : Bool) : Bool :=
  (pastor && resignationJustCause && bishopAccepted)

/-- Sufficient local test: fixing bishopAccepted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorResignationValidityGate_blocked (pastor : Bool) (resignationJustCause : Bool) :
    pastorResignationValidityGate pastor resignationJustCause false = false := by
  cases pastor <;> cases resignationJustCause <;> decide

/-- [p1] Termination by lapse for valid fixed appointment. -/
def pastorFixedTermExpiry (pastor : Bool) (validFixedTerm : Bool) (elapsedTerm : Bool) : Bool :=
  (pastor && validFixedTerm && elapsedTerm)

/-- Sufficient local test: fixing elapsedTerm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorFixedTermExpiry_blocked (pastor : Bool) (validFixedTerm : Bool) :
    pastorFixedTermExpiry pastor validFixedTerm false = false := by
  cases pastor <;> cases validFixedTerm <;> decide

/-- [p2] c.682 §2 applicable to removal. -/
def religiousPastorRemovalRule (pastor : Bool) (religiousInstituteOrSocietyCleric : Bool) : Bool :=
  (pastor && religiousInstituteOrSocietyCleric)

/-- Sufficient local test: fixing religiousInstituteOrSocietyCleric = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousPastorRemovalRule_blocked (pastor : Bool) :
    religiousPastorRemovalRule pastor false = false := by
  cases pastor <;> decide

/-- [p3] Support and housing under conference norms. -/
def retiredPastorSupportDuty (diocesanBishop : Bool) (retiredPastor : Bool) : Bool :=
  (diocesanBishop && retiredPastor)

/-- Sufficient local test: fixing retiredPastor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem retiredPastorSupportDuty_blocked (diocesanBishop : Bool) :
    retiredPastorSupportDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon538
