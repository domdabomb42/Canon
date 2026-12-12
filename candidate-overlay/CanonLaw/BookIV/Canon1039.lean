import Std

namespace CanonLaw.BookIV.Canon1039

/- Canon 1039: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Five-day minimum. -/
def retreatDurationGate (days : Nat) : Bool :=
  (decide (days ≥ 5))

/-- Ordinary fixes place/manner and verifies retreat done before ordination. -/
def retreatArrangementsDuty (ordinary : Bool) (candidateForOrdination : Bool) : Bool :=
  (ordinary && candidateForOrdination)

/-- Sufficient local test: fixing candidateForOrdination = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem retreatArrangementsDuty_blocked (ordinary : Bool) :
    retreatArrangementsDuty ordinary false = false := by
  cases ordinary <;> decide

end CanonLaw.BookIV.Canon1039
