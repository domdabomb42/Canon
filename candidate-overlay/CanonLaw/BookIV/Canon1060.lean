import Std

namespace CanonLaw.BookIV.Canon1060

/- Canon 1060: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Presumption of validity, not actual validity conclusion. -/
def favorOfMarriage (marriageCelebrated : Bool) (doubt : Bool) (contraryNotProven : Bool) : Bool :=
  (marriageCelebrated && doubt && contraryNotProven)

/-- Sufficient local test: fixing contraryNotProven = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem favorOfMarriage_blocked (marriageCelebrated : Bool) (doubt : Bool) :
    favorOfMarriage marriageCelebrated doubt false = false := by
  cases marriageCelebrated <;> cases doubt <;> decide

end CanonLaw.BookIV.Canon1060
