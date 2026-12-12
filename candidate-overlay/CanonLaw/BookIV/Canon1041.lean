import Std

namespace CanonLaw.BookIV.Canon1041

/- Canon 1041: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 6: local irregularity route. -/
def reservedActIrregularity (reservedAct : Bool) (lacksOrder : Bool) (prohibitedByImposedOrDeclaredPenalty : Bool) : Bool :=
  (reservedAct && (lacksOrder || prohibitedByImposedOrDeclaredPenalty))

/-- Sufficient local test: fixing reservedAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reservedActIrregularity_blocked (lacksOrder : Bool) (prohibitedByImposedOrDeclaredPenalty : Bool) :
    reservedActIrregularity false lacksOrder prohibitedByImposedOrDeclaredPenalty = false := by
  cases lacksOrder <;> cases prohibitedByImposedOrDeclaredPenalty <;> decide

/-- Sufficient local test: fixing reservedAct = true, prohibitedByImposedOrDeclaredPenalty = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reservedActIrregularity_sufficient (lacksOrder : Bool) :
    reservedActIrregularity true lacksOrder true = true := by
  cases lacksOrder <;> decide

/-- maini1: Receiving orders irregularity requires expert-informed judgment. -/
def psychicUnfitnessIrregularity (psychicIllness : Bool) (expertsConsulted : Bool) (judgedUnfitForMinistry : Bool) : Bool :=
  (psychicIllness && expertsConsulted && judgedUnfitForMinistry)

/-- Sufficient local test: fixing judgedUnfitForMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem psychicUnfitnessIrregularity_blocked (psychicIllness : Bool) (expertsConsulted : Bool) :
    psychicUnfitnessIrregularity psychicIllness expertsConsulted false = false := by
  cases psychicIllness <;> cases expertsConsulted <;> decide

/-- maini2: Receiving orders irregularity; delict classification external. -/
def apostasyHeresySchismIrregularity (committedDelictApostasyHeresySchism : Bool) : Bool :=
  committedDelictApostasyHeresySchism

/-- maini3: Civil attempted marriage included; applicable status facts external. -/
def attemptedMarriageIrregularity (attemptedMarriage : Bool) (personallyImpededByBondOrdersOrPerpetualVow : Bool) (otherPartyBoundByMarriageOrVow : Bool) : Bool :=
  (attemptedMarriage && (personallyImpededByBondOrdersOrPerpetualVow || otherPartyBoundByMarriageOrVow))

/-- Sufficient local test: fixing attemptedMarriage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem attemptedMarriageIrregularity_blocked (personallyImpededByBondOrdersOrPerpetualVow : Bool) (otherPartyBoundByMarriageOrVow : Bool) :
    attemptedMarriageIrregularity false personallyImpededByBondOrdersOrPerpetualVow otherPartyBoundByMarriageOrVow = false := by
  cases personallyImpededByBondOrdersOrPerpetualVow <;> cases otherPartyBoundByMarriageOrVow <;> decide

/-- Sufficient local test: fixing attemptedMarriage = true, otherPartyBoundByMarriageOrVow = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem attemptedMarriageIrregularity_sufficient (personallyImpededByBondOrdersOrPerpetualVow : Bool) :
    attemptedMarriageIrregularity true personallyImpededByBondOrdersOrPerpetualVow true = true := by
  cases personallyImpededByBondOrdersOrPerpetualVow <;> decide

/-- maini4: Receiving orders irregularity; cooperation refers to either delict. -/
def homicideAbortionIrregularity (voluntaryHomicide : Bool) (procuredCompletedAbortion : Bool) (positiveCooperation : Bool) : Bool :=
  (voluntaryHomicide || procuredCompletedAbortion || positiveCooperation)

/-- Sufficient local test: fixing positiveCooperation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem homicideAbortionIrregularity_sufficient (voluntaryHomicide : Bool) (procuredCompletedAbortion : Bool) :
    homicideAbortionIrregularity voluntaryHomicide procuredCompletedAbortion true = true := by
  cases voluntaryHomicide <;> cases procuredCompletedAbortion <;> decide

/-- maini5: Receiving orders irregularity; no medical or moral assessment inferred. -/
def graveMutilationSuicideAttemptIrregularity (graveMaliciousMutilation : Bool) (attemptedSuicide : Bool) : Bool :=
  (graveMaliciousMutilation || attemptedSuicide)

/-- Sufficient local test: fixing attemptedSuicide = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem graveMutilationSuicideAttemptIrregularity_sufficient (graveMaliciousMutilation : Bool) :
    graveMutilationSuicideAttemptIrregularity graveMaliciousMutilation true = true := by
  cases graveMaliciousMutilation <;> decide

end CanonLaw.BookIV.Canon1041
