import Std

namespace CanonLaw.BookIV.Canon1017

/- Canon 1017: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Territorial permission condition. -/
def externalOrdinationPermissionGate (outsideJurisdiction : Bool) (diocesanBishopPermission : Bool) : Bool :=
  ((!outsideJurisdiction) || diocesanBishopPermission)

/-- Sufficient local test: fixing diocesanBishopPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalOrdinationPermissionGate_sufficient (outsideJurisdiction : Bool) :
    externalOrdinationPermissionGate outsideJurisdiction true = true := by
  cases outsideJurisdiction <;> decide

end CanonLaw.BookIV.Canon1017
