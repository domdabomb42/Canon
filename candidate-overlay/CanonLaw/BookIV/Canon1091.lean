import Std

namespace CanonLaw.BookIV.Canon1091

/- Canon 1091: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §§1–2: direct and specified collateral consanguinity; non-dispensable lines separately. -/
def bloodRelationshipBarrier (directLine : Bool) (collateral : Bool) (collateralDegree : Nat) (notDispensed : Bool) : Bool :=
  (notDispensed && (directLine || (collateral && (decide (collateralDegree ≥ 2)) && (decide (collateralDegree ≤ 4)))))

/-- p2: Collateral impediment through fourth degree; degree two cannot be dispensed. -/
def collateralConsanguinityImpediment (collateral : Bool) (degree : Nat) (noValidDispensation : Bool) : Bool :=
  (collateral && (decide (degree ≥ 2)) && (decide (degree ≤ 4)) && noValidDispensation)

/-- p3: Impediment does not multiply by multiple lines. -/
def consanguinityNonmultiplication (multipleLinesOfConsanguinity : Bool) : Bool :=
  multipleLinesOfConsanguinity

/-- p4: Absolute permission bar during specified doubt, not a declaration of nullity. -/
def consanguinityDoubtMarriageBar (doubtDirectLine : Bool) (doubtSecondCollateral : Bool) : Bool :=
  (doubtDirectLine || doubtSecondCollateral)

/-- Sufficient local test: fixing doubtSecondCollateral = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consanguinityDoubtMarriageBar_sufficient (doubtDirectLine : Bool) :
    consanguinityDoubtMarriageBar doubtDirectLine true = true := by
  cases doubtDirectLine <;> decide

/-- All direct degrees; non-dispensable under 1078 §3. -/
def directConsanguinityInvalidity (directConsanguinity : Bool) : Bool :=
  directConsanguinity

end CanonLaw.BookIV.Canon1091
