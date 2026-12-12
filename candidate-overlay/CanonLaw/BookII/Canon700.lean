import Std

namespace CanonLaw.BookII.Canon700

/- Canon 700: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2023 revised time threshold; calendar computation and other procedural requirements separate. -/
def recourseTimeGate (receivedNotice : Bool) (elapsedDays : Nat) : Bool :=
  (receivedNotice && (decide (elapsedDays ≤ 30)))

/-- [main] 2023 rule: force upon notice, suspensive recourse distinguished from underlying validity. -/
def dismissalNoticeForceGate (decreeValid : Bool) (notificationReceived : Bool) (recoursePending : Bool) : Bool :=
  (decreeValid && notificationReceived && (!recoursePending))

/-- Sufficient local test: fixing recoursePending = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalNoticeForceGate_blocked (decreeValid : Bool) (notificationReceived : Bool) :
    dismissalNoticeForceGate decreeValid notificationReceived true = false := by
  cases decreeValid <;> cases notificationReceived <;> decide

/-- [main] 2023 recourse information needed for validity; interpretation of exact notice content external. -/
def dismissalDecreeRecourseContentGate (statesRecourseRight : Bool) (statesThirtyDays : Bool) (statesNoPrior1734Petition : Bool) : Bool :=
  (statesRecourseRight && statesThirtyDays && statesNoPrior1734Petition)

/-- Sufficient local test: fixing statesNoPrior1734Petition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalDecreeRecourseContentGate_blocked (statesRecourseRight : Bool) (statesThirtyDays : Bool) :
    dismissalDecreeRecourseContentGate statesRecourseRight statesThirtyDays false = false := by
  cases statesRecourseRight <;> cases statesThirtyDays <;> decide

end CanonLaw.BookII.Canon700
