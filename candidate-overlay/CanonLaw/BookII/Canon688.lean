import Std

namespace CanonLaw.BookII.Canon688

/- Canon 688: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2022 amended §2; confirmation for specified monastery. -/
def temporaryDepartureGate (temporarilyProfessed : Bool) (graveCause : Bool) (supremeModerator : Bool) (councilConsent : Bool) (autonomousMonastery615 : Bool) (bishopConfirmation : Bool) : Bool :=
  (temporarilyProfessed && graveCause && supremeModerator && councilConsent && ((!autonomousMonastery615) || bishopConfirmation))

/-- Sufficient local test: fixing councilConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryDepartureGate_blocked (temporarilyProfessed : Bool) (graveCause : Bool) (supremeModerator : Bool) (autonomousMonastery615 : Bool) (bishopConfirmation : Bool) :
    temporaryDepartureGate temporarilyProfessed graveCause supremeModerator false autonomousMonastery615 bishopConfirmation = false := by
  cases temporarilyProfessed <;> cases graveCause <;> cases supremeModerator <;> cases autonomousMonastery615 <;> cases bishopConfirmation <;> decide

/-- [p1] Free departure at term expiration. -/
def completedTermDepartureRight (temporaryProfessionTermCompleted : Bool) (wishesLeave : Bool) : Bool :=
  (temporaryProfessionTermCompleted && wishesLeave)

/-- Sufficient local test: fixing wishesLeave = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem completedTermDepartureRight_blocked (temporaryProfessionTermCompleted : Bool) :
    completedTermDepartureRight temporaryProfessionTermCompleted false = false := by
  cases temporaryProfessionTermCompleted <;> decide

end CanonLaw.BookII.Canon688
