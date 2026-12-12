import Std

namespace CanonLaw.BookII.Canon648

/- Canon 648: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: necessary duration; c.647 §3 separately accounted. -/
def minimumCommunityDuration (communityMonths : Nat) : Bool :=
  (decide (communityMonths ≥ 12))

/-- [p2] Additional apostolic exercise periods. -/
def novitiateApostolicPeriodGate (constitutionsProvide : Bool) (outsideCommunityExercises : Bool) (additionalToRequiredPeriod : Bool) : Bool :=
  (constitutionsProvide && outsideCommunityExercises && additionalToRequiredPeriod)

/-- Sufficient local test: fixing additionalToRequiredPeriod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem novitiateApostolicPeriodGate_blocked (constitutionsProvide : Bool) (outsideCommunityExercises : Bool) :
    novitiateApostolicPeriodGate constitutionsProvide outsideCommunityExercises false = false := by
  cases constitutionsProvide <;> cases outsideCommunityExercises <;> decide

/-- [p3] Maximum duration requirement; distinction from express validity minimum. -/
def novitiateMaximumDurationGate (years : Nat) : Bool :=
  (decide (years ≤ 2))

end CanonLaw.BookII.Canon648
