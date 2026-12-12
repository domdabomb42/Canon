import Std

namespace CanonLaw.BookI.Canon152

/- Canon 152: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prohibition on incompatible offices in one holder. -/
def incompatibleConferralProhibited (sameHolder : Bool) (incompatibleOffices : Bool) : Bool :=
  (sameHolder && incompatibleOffices)

/-- Sufficient local test: fixing incompatibleOffices = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incompatibleConferralProhibited_blocked (sameHolder : Bool) :
    incompatibleConferralProhibited sameHolder false = false := by
  cases sameHolder <;> decide

end CanonLaw.BookI.Canon152
