import Std

namespace CanonLaw.BookIV.Canon1028

/- Canon 1028: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prior instruction on order and obligations. -/
def instructionDuty (competentSuperior : Bool) (candidateForOrder : Bool) : Bool :=
  (competentSuperior && candidateForOrder)

/-- Sufficient local test: fixing candidateForOrder = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instructionDuty_blocked (competentSuperior : Bool) :
    instructionDuty competentSuperior false = false := by
  cases competentSuperior <;> decide

end CanonLaw.BookIV.Canon1028
