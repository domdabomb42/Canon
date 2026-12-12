import Std

namespace CanonLaw.BookII.Canon643

/- Canon 643: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: enumerated invalidity causes; proper-law additional impediments separate. -/
def novitiateExplicitImpediment (age : Nat) (subsistingMarriage : Bool) (otherBondOrIncorporation : Bool) (transferException : Bool) (coercionOrFraud : Bool) (concealedPriorIncorporation : Bool) : Bool :=
  ((decide (age < 17)) || subsistingMarriage || (otherBondOrIncorporation && (!transferException)) || coercionOrFraud || concealedPriorIncorporation)

/-- [p1i1] Explicit invalidity ground. -/
def novitiateAgeInvalidity (age : Nat) : Bool :=
  (decide (age < 17))

/-- [p1i2] Marriage must no longer subsist. -/
def novitiateMarriageInvalidity (subsistingMarriage : Bool) : Bool :=
  subsistingMarriage

/-- [p1i3] Preserve c.684 transfer exception. -/
def novitiateExistingBondInvalidity (existingBondOrIncorporation : Bool) (transfer684Exception : Bool) : Bool :=
  (existingBondOrIncorporation && (!transfer684Exception))

/-- Sufficient local test: fixing transfer684Exception = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem novitiateExistingBondInvalidity_blocked (existingBondOrIncorporation : Bool) :
    novitiateExistingBondInvalidity existingBondOrIncorporation true = false := by
  cases existingBondOrIncorporation <;> decide

/-- [p1i4] Either side affected. -/
def novitiateCoercionFraudInvalidity (candidateInducedForceFearFraud : Bool) (superiorInducedForceFearFraud : Bool) : Bool :=
  (candidateInducedForceFearFraud || superiorInducedForceFearFraud)

/-- Sufficient local test: fixing superiorInducedForceFearFraud = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem novitiateCoercionFraudInvalidity_sufficient (candidateInducedForceFearFraud : Bool) :
    novitiateCoercionFraudInvalidity candidateInducedForceFearFraud true = true := by
  cases candidateInducedForceFearFraud <;> decide

/-- [p1i5] Specific concealment ground. -/
def novitiateConcealmentInvalidity (concealedPriorIncorporation : Bool) : Bool :=
  concealedPriorIncorporation

/-- [p2] Additional expressly invalidating impediments possible; do not equate every condition to invalidity. -/
def novitiateAdditionalInvalidatingCondition (properLawInvalidatingCondition : Bool) (breached : Bool) : Bool :=
  (properLawInvalidatingCondition && breached)

/-- Sufficient local test: fixing breached = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem novitiateAdditionalInvalidatingCondition_blocked (properLawInvalidatingCondition : Bool) :
    novitiateAdditionalInvalidatingCondition properLawInvalidatingCondition false = false := by
  cases properLawInvalidatingCondition <;> decide

end CanonLaw.BookII.Canon643
