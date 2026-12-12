import Std

namespace CanonLaw.BookV.Canon1288

/- Canon 1288: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Permission to initiate or contest civil litigation. -/
def civilLitigationPermissionGate (publicJuridicPersonLitigation : Bool) (ownOrdinaryWrittenPermission : Bool) : Bool :=
  ((!publicJuridicPersonLitigation) || ownOrdinaryWrittenPermission)

/-- Sufficient local test: fixing ownOrdinaryWrittenPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilLitigationPermissionGate_sufficient (publicJuridicPersonLitigation : Bool) :
    civilLitigationPermissionGate publicJuridicPersonLitigation true = true := by
  cases publicJuridicPersonLitigation <;> decide

end CanonLaw.BookV.Canon1288
