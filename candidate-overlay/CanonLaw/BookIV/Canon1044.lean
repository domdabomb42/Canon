import Std

namespace CanonLaw.BookIV.Canon1044

/- Canon 1044: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §2 item 1: impediment to exercising orders. -/
def exerciseImpeded (illegitimateOrdinationWithImpediment : Bool) : Bool :=
  illegitimateOrdinationWithImpediment

/-- p1i1: Irregular for exercise. -/
def illegitimatelyReceivedIrregularExerciseBar (illegitimatelyReceivedOrders : Bool) (affectedByReceivingIrregularity : Bool) : Bool :=
  (illegitimatelyReceivedOrders && affectedByReceivingIrregularity)

/-- Sufficient local test: fixing affectedByReceivingIrregularity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem illegitimatelyReceivedIrregularExerciseBar_blocked (illegitimatelyReceivedOrders : Bool) :
    illegitimatelyReceivedIrregularExerciseBar illegitimatelyReceivedOrders false = false := by
  cases illegitimatelyReceivedOrders <;> decide

/-- p1i2: Publicity required for this route. -/
def publicApostasyHeresySchismExerciseIrregularity (delict1041n2 : Bool) (publicDelict : Bool) : Bool :=
  (delict1041n2 && publicDelict)

/-- Sufficient local test: fixing publicDelict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicApostasyHeresySchismExerciseIrregularity_blocked (delict1041n2 : Bool) :
    publicApostasyHeresySchismExerciseIrregularity delict1041n2 false = false := by
  cases delict1041n2 <;> decide

/-- p1i3: Exercise irregularity. -/
def otherDelictExerciseIrregularity (committedDelict1041n3to6 : Bool) : Bool :=
  committedDelict1041n3to6

/-- p2i1: Simple impediment to exercise. -/
def illegitimatelyReceivedSimpleExerciseImpediment (illegitimatelyReceivedOrders : Bool) (affectedBySimpleImpediment : Bool) : Bool :=
  (illegitimatelyReceivedOrders && affectedBySimpleImpediment)

/-- Sufficient local test: fixing affectedBySimpleImpediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem illegitimatelyReceivedSimpleExerciseImpediment_blocked (illegitimatelyReceivedOrders : Bool) :
    illegitimatelyReceivedSimpleExerciseImpediment illegitimatelyReceivedOrders false = false := by
  cases illegitimatelyReceivedOrders <;> decide

/-- p2i2: Exercise impeded pending ordinary's expert-informed permission. -/
def psychicIllnessExerciseImpediment (illness1041n1 : Bool) (ordinaryPermissionAfterExpertConsult : Bool) : Bool :=
  (illness1041n1 && (!ordinaryPermissionAfterExpertConsult))

/-- Sufficient local test: fixing ordinaryPermissionAfterExpertConsult = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem psychicIllnessExerciseImpediment_blocked (illness1041n1 : Bool) :
    psychicIllnessExerciseImpediment illness1041n1 true = false := by
  cases illness1041n1 <;> decide

end CanonLaw.BookIV.Canon1044
