import Std

namespace CanonLaw.BookIV.Canon1152

/- Canon 1152: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: separation right distinct from dissolution. -/
def adulterySeparationGate (otherAdultery : Bool) (notCondoned : Bool) (notConsented : Bool) (notCaused : Bool) (notAlsoAdultery : Bool) : Bool :=
  (otherAdultery && notCondoned && notConsented && notCaused && notAlsoAdultery)

/-- Sufficient local test: fixing notAlsoAdultery = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem adulterySeparationGate_blocked (otherAdultery : Bool) (notCondoned : Bool) (notConsented : Bool) (notCaused : Bool) :
    adulterySeparationGate otherAdultery notCondoned notConsented notCaused false = false := by
  cases otherAdultery <;> cases notCondoned <;> cases notConsented <;> cases notCaused <;> decide

/-- p2: Actual tacit condonation ground. -/
def tacitCondonationGround (innocentSpouse : Bool) (certainAdultery : Bool) (voluntaryMaritalRelations : Bool) : Bool :=
  (innocentSpouse && certainAdultery && voluntaryMaritalRelations)

/-- Sufficient local test: fixing voluntaryMaritalRelations = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem tacitCondonationGround_blocked (innocentSpouse : Bool) (certainAdultery : Bool) :
    tacitCondonationGround innocentSpouse certainAdultery false = false := by
  cases innocentSpouse <;> cases certainAdultery <;> decide

/-- p2: Presumption not conclusive factual determination. -/
def condonationPresumption (conjugalLivingSixMonths : Bool) (noCivilOrChurchRecourse : Bool) : Bool :=
  (conjugalLivingSixMonths && noCivilOrChurchRecourse)

/-- Sufficient local test: fixing noCivilOrChurchRecourse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem condonationPresumption_blocked (conjugalLivingSixMonths : Bool) :
    condonationPresumption conjugalLivingSixMonths false = false := by
  cases conjugalLivingSixMonths <;> decide

/-- p3: Introduce case within six months; authority considers reconciliation. -/
def separationCauseFilingDuty (innocentSpouse : Bool) (voluntarySeparation : Bool) : Bool :=
  (innocentSpouse && voluntarySeparation)

/-- Sufficient local test: fixing voluntarySeparation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separationCauseFilingDuty_blocked (innocentSpouse : Bool) :
    separationCauseFilingDuty innocentSpouse false = false := by
  cases innocentSpouse <;> decide

/-- Recommendation of forgiveness and preserving conjugal life, not extinguishing separation right. -/
def adulterousSpouseForgivenessRecommendation (spouseAdultery : Bool) : Bool :=
  spouseAdultery

end CanonLaw.BookIV.Canon1152
