import Std

namespace CanonLaw.BookII.Canon561

/- Canon 561: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Permission requirement distinct from sacramental validity. -/
def sacredFunctionPermissionGate (rectorPermission : Bool) (otherLegitimateSuperiorPermission : Bool) : Bool :=
  (rectorPermission || otherLegitimateSuperiorPermission)

/-- Sufficient local test: fixing otherLegitimateSuperiorPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacredFunctionPermissionGate_sufficient (rectorPermission : Bool) :
    sacredFunctionPermissionGate rectorPermission true = true := by
  cases rectorPermission <;> decide

end CanonLaw.BookII.Canon561
