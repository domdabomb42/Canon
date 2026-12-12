import Std

namespace CanonLaw.BookIV.Canon1035

/- Canon 1035: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: six-month minimum. -/
def acolyteIntervalGate (months : Nat) : Bool :=
  (decide (months ≥ 6))

/-- p1: Both ministries and suitable exercise before diaconate. -/
def institutedMinistriesExerciseGate (lectorReceived : Bool) (acolyteReceived : Bool) (suitableExercisePeriod : Bool) : Bool :=
  (lectorReceived && acolyteReceived && suitableExercisePeriod)

/-- Sufficient local test: fixing suitableExercisePeriod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem institutedMinistriesExerciseGate_blocked (lectorReceived : Bool) (acolyteReceived : Bool) :
    institutedMinistriesExerciseGate lectorReceived acolyteReceived false = false := by
  cases lectorReceived <;> cases acolyteReceived <;> decide

end CanonLaw.BookIV.Canon1035
