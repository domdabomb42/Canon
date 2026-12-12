import Std

namespace CanonLaw.BookI.Canon18

/- Canon 18: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Strict construction triggered by any of three classifications. -/
def strictRequired (penal : Bool) (restrictsRights : Bool) (exception : Bool) : Bool :=
  (penal || restrictsRights || exception)

/-- Sufficient local test: fixing exception = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem strictRequired_sufficient (penal : Bool) (restrictsRights : Bool) :
    strictRequired penal restrictsRights true = true := by
  cases penal <;> cases restrictsRights <;> decide

end CanonLaw.BookI.Canon18
