import Std

namespace CanonLaw.BookIV.Canon900

/- Canon 900: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: priestly ordination necessary for valid Eucharistic consecration. -/
def consecrationMinisterGate (validlyOrdainedPriest : Bool) : Bool :=
  validlyOrdainedPriest

/-- p2: Separate celebration liceity route. -/
def priestCelebrationLiceityGate (priest : Bool) (notCanonicallyImpeded : Bool) (observesLaw : Bool) : Bool :=
  (priest && notCanonicallyImpeded && observesLaw)

/-- Sufficient local test: fixing observesLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priestCelebrationLiceityGate_blocked (priest : Bool) (notCanonicallyImpeded : Bool) :
    priestCelebrationLiceityGate priest notCanonicallyImpeded false = false := by
  cases priest <;> cases notCanonicallyImpeded <;> decide

end CanonLaw.BookIV.Canon900
