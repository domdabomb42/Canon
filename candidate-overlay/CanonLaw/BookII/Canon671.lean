import Std

namespace CanonLaw.BookII.Canon671

/- Canon 671: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Permission requirement, no claim of validity. -/
def outsideOfficePermissionGate (religious : Bool) (outsideOffice : Bool) (legitimateSuperiorPermission : Bool) : Bool :=
  (religious && outsideOffice && legitimateSuperiorPermission)

/-- Sufficient local test: fixing legitimateSuperiorPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem outsideOfficePermissionGate_blocked (religious : Bool) (outsideOffice : Bool) :
    outsideOfficePermissionGate religious outsideOffice false = false := by
  cases religious <;> cases outsideOffice <;> decide

end CanonLaw.BookII.Canon671
