import Std

namespace CanonLaw.BookII.Canon745

/- Canon 745: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Three-year limit and clerical consent. -/
def outsideResidenceGate (definitivelyIncorporated : Bool) (supremeModerator : Bool) (councilConsent : Bool) (years : Nat) (cleric : Bool) (ordinaryConsent : Bool) : Bool :=
  (definitivelyIncorporated && supremeModerator && councilConsent && (decide (years ≤ 3)) && ((!cleric) || ordinaryConsent))

/-- Only incompatible rights and obligations suspended; care of moderators continues. -/
def outsideResidenceIncompatibleDutiesSuspended (validOutsideResidenceIndult : Bool) (incompatibleWithNewCondition : Bool) : Bool :=
  (validOutsideResidenceIndult && incompatibleWithNewCondition)

/-- Sufficient local test: fixing incompatibleWithNewCondition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem outsideResidenceIncompatibleDutiesSuspended_blocked (validOutsideResidenceIndult : Bool) :
    outsideResidenceIncompatibleDutiesSuspended validOutsideResidenceIndult false = false := by
  cases validOutsideResidenceIndult <;> decide

/-- Member remains under care of moderators; cleric also under local ordinary. -/
def outsideResidenceModeratorCareContinues (validOutsideResidenceIndult : Bool) : Bool :=
  validOutsideResidenceIndult

end CanonLaw.BookII.Canon745
