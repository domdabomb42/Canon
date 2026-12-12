import Std

namespace CanonLaw.BookII.Canon597

/- Canon 597: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Eligibility, not automatic admission. -/
def admissionGate (catholic : Bool) (rightIntention : Bool) (requiredQualities : Bool) (impeded : Bool) (suitablyPrepared : Bool) : Bool :=
  (catholic && rightIntention && requiredQualities && (!impeded) && suitablyPrepared)

/-- Sufficient local test: fixing suitablyPrepared = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admissionGate_blocked (catholic : Bool) (rightIntention : Bool) (requiredQualities : Bool) (impeded : Bool) :
    admissionGate catholic rightIntention requiredQualities impeded false = false := by
  cases catholic <;> cases rightIntention <;> cases requiredQualities <;> cases impeded <;> decide

/-- [p2] No admission without suitable preparation; separate from enumerated impediments. -/
def admissionPreparationBar (candidate : Bool) (suitablePreparation : Bool) : Bool :=
  (candidate && (!suitablePreparation))

/-- Sufficient local test: fixing suitablePreparation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admissionPreparationBar_blocked (candidate : Bool) :
    admissionPreparationBar candidate true = false := by
  cases candidate <;> decide

end CanonLaw.BookII.Canon597
