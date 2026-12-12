import Std

namespace CanonLaw.BookII.Canon721

/- Canon 721: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: listed impediments; additional constitutional grounds separate. -/
def probationInvalidity (age : Nat) (otherBondOrIncorporation : Bool) (subsistingMarriage : Bool) : Bool :=
  ((decide (age < 18)) || otherBondOrIncorporation || subsistingMarriage)

/-- [p1i1] Age of majority under c.97. -/
def secularProbationAgeInvalidity (age : Nat) : Bool :=
  (decide (age < 18))

/-- [p1i2] Existing bond/institution ground. -/
def secularProbationPriorBondInvalidity (existingSacredBondOrSocietyIncorporation : Bool) : Bool :=
  existingSacredBondOrSocietyIncorporation

/-- [p1i3] Spouse while marriage subsists. -/
def secularProbationMarriageInvalidity (subsistingMarriage : Bool) : Bool :=
  subsistingMarriage

/-- [p2] Additional invalidating conditions if constitution specifies. -/
def secularAdditionalInvalidatingCondition (constitutionInvalidatingCondition : Bool) (breached : Bool) : Bool :=
  (constitutionInvalidatingCondition && breached)

/-- Sufficient local test: fixing breached = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularAdditionalInvalidatingCondition_blocked (constitutionInvalidatingCondition : Bool) :
    secularAdditionalInvalidatingCondition constitutionInvalidatingCondition false = false := by
  cases constitutionInvalidatingCondition <;> decide

/-- [p4] Suitability condition; English §3 / Latin page §4 discrepancy; not automatically express invalidity. -/
def secularMaturitySuitabilityGate (necessaryMaturity : Bool) : Bool :=
  necessaryMaturity

end CanonLaw.BookII.Canon721
