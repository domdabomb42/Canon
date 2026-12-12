import Std

namespace CanonLaw.BookI.Canon57

/- Canon 57: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default completed canonical months; special term adjudicated separately; trigger law/petition/recourse supplied. -/
def deadlineReached (trigger : Bool) (elapsed : Nat) (specialTerm : Bool) (specialTermElapsed : Bool) : Bool :=
  (trigger && ((specialTerm && specialTermElapsed) || ((!specialTerm) && (decide (elapsed ≥ 3)))))

/-- §2: negative presumption limited to further recourse. -/
def negativeForRecourse (deadlineElapsed : Bool) (decreeIssued : Bool) : Bool :=
  (deadlineElapsed && (!decreeIssued))

/-- Sufficient local test: fixing decreeIssued = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem negativeForRecourse_blocked (deadlineElapsed : Bool) :
    negativeForRecourse deadlineElapsed true = false := by
  cases deadlineElapsed <;> decide

/-- §3: duty to issue decree survives negative presumption; repair subject to c.128. -/
def dutyPersists (negativePresumed : Bool) : Bool :=
  negativePresumed

/-- §1: response obligation before the deadline, not merely when deadline elapses. -/
def responseDutyTriggered (lawOrders : Bool) (interestedParty : Bool) (petitionOrRecourseLegitimate : Bool) : Bool :=
  (lawOrders || (interestedParty && petitionOrRecourseLegitimate))

/-- Sufficient local test: fixing lawOrders = false, petitionOrRecourseLegitimate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem responseDutyTriggered_blocked (interestedParty : Bool) :
    responseDutyTriggered false interestedParty false = false := by
  cases interestedParty <;> decide

/-- Sufficient local test: fixing lawOrders = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem responseDutyTriggered_sufficient (interestedParty : Bool) (petitionOrRecourseLegitimate : Bool) :
    responseDutyTriggered true interestedParty petitionOrRecourseLegitimate = true := by
  cases interestedParty <;> cases petitionOrRecourseLegitimate <;> decide

/-- §3: repair of possible harm under c.128; no strict-liability inference from silence. -/
def damageRepairDuty (negativePresumed : Bool) (damageCaused : Bool) (canon128Ground : Bool) : Bool :=
  (negativePresumed && damageCaused && canon128Ground)

/-- Sufficient local test: fixing canon128Ground = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem damageRepairDuty_blocked (negativePresumed : Bool) (damageCaused : Bool) :
    damageRepairDuty negativePresumed damageCaused false = false := by
  cases negativePresumed <;> cases damageCaused <;> decide

end CanonLaw.BookI.Canon57
