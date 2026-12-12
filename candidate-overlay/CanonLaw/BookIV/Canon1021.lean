import Std

namespace CanonLaw.BookIV.Canon1021

/- Canon 1021: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Recipient bishop condition. -/
def otherRiteLetterGate (bishopInCommunion : Bool) (sameRite : Bool) (apostolicIndult : Bool) : Bool :=
  (bishopInCommunion && (sameRite || apostolicIndult))

/-- Sufficient local test: fixing bishopInCommunion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherRiteLetterGate_blocked (sameRite : Bool) (apostolicIndult : Bool) :
    otherRiteLetterGate false sameRite apostolicIndult = false := by
  cases sameRite <;> cases apostolicIndult <;> decide

/-- Sufficient local test: fixing bishopInCommunion = true, apostolicIndult = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherRiteLetterGate_sufficient (sameRite : Bool) :
    otherRiteLetterGate true sameRite true = true := by
  cases sameRite <;> decide

end CanonLaw.BookIV.Canon1021
