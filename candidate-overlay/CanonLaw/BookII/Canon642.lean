import Std

namespace CanonLaw.BookII.Canon642

/- Canon 642: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Qualifications, privacy safeguards separate. -/
def candidateSuitabilityGate (requiredAge : Bool) (health : Bool) (suitableCharacter : Bool) (maturity : Bool) : Bool :=
  (requiredAge && health && suitableCharacter && maturity)

/-- Sufficient local test: fixing maturity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem candidateSuitabilityGate_blocked (requiredAge : Bool) (health : Bool) (suitableCharacter : Bool) :
    candidateSuitabilityGate requiredAge health suitableCharacter false = false := by
  cases requiredAge <;> cases health <;> cases suitableCharacter <;> decide

end CanonLaw.BookII.Canon642
