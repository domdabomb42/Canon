import Std

namespace CanonLaw.BookIV.Canon919

/- Canon 919: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §§1 and 3: exceptions to ordinary one-hour fast, with separate priest exception. -/
def fastException (waterOrMedicine : Bool) (elderlyInfirmOrCarer : Bool) : Bool :=
  (waterOrMedicine || elderlyInfirmOrCarer)

/-- Sufficient local test: fixing elderlyInfirmOrCarer = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fastException_sufficient (waterOrMedicine : Bool) :
    fastException waterOrMedicine true = true := by
  cases waterOrMedicine <;> decide

/-- p2: Priestly exception to preceding interval. -/
def repeatMassFastException (priest : Bool) (secondOrThirdMassSameDay : Bool) : Bool :=
  (priest && secondOrThirdMassSameDay)

/-- Sufficient local test: fixing secondOrThirdMassSameDay = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repeatMassFastException_blocked (priest : Bool) :
    repeatMassFastException priest false = false := by
  cases priest <;> decide

/-- p3: Distinct exception; no requirement that caregiver personally be sick. -/
def healthCareFastException (elderly : Bool) (infirm : Bool) (caregiver : Bool) : Bool :=
  (elderly || infirm || caregiver)

/-- Sufficient local test: fixing caregiver = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem healthCareFastException_sufficient (elderly : Bool) (infirm : Bool) :
    healthCareFastException elderly infirm true = true := by
  cases elderly <;> cases infirm <;> decide

/-- Ordinary one-hour abstinence; §§2–3 exceptions adjudicated separately. -/
def communionFastViolation (minutesBeforeCommunion : Nat) (foodOrDrink : Bool) (waterOrMedicine : Bool) (applicableSpecialException : Bool) : Bool :=
  ((decide (minutesBeforeCommunion < 60)) && foodOrDrink && (!waterOrMedicine) && (!applicableSpecialException))

end CanonLaw.BookIV.Canon919
