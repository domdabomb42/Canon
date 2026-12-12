import Std

namespace CanonLaw.BookII.Canon701

/- Canon 701: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Removes this specific post-dismissal bar. -/
def ordersExerciseGate (dismissedCleric : Bool) (bishopReceivesOrPermits : Bool) : Bool :=
  (dismissedCleric && bishopReceivesOrPermits)

/-- Sufficient local test: fixing bishopReceivesOrPermits = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordersExerciseGate_blocked (dismissedCleric : Bool) :
    ordersExerciseGate dismissedCleric false = false := by
  cases dismissedCleric <;> decide

/-- [main] Vows and profession-derived rights/duties cease by law; orders remain distinct. -/
def dismissalVowAndMembershipEffect (legitimateDismissal : Bool) (effective : Bool) : Bool :=
  (legitimateDismissal && effective)

/-- Sufficient local test: fixing effective = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalVowAndMembershipEffect_blocked (legitimateDismissal : Bool) :
    dismissalVowAndMembershipEffect legitimateDismissal false = false := by
  cases legitimateDismissal <;> decide

end CanonLaw.BookII.Canon701
