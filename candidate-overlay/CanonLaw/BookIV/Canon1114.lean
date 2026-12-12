import Std

namespace CanonLaw.BookIV.Canon1114

/- Canon 1114: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Free status and pastor permission if possible. -/
def assistantLiceityGate (freeStatusEstablished : Bool) (generalDelegation : Bool) (pastorPermissionPossible : Bool) (pastorPermission : Bool) : Bool :=
  (freeStatusEstablished && ((!generalDelegation) || (!pastorPermissionPossible) || pastorPermission))

/-- Sufficient local test: fixing freeStatusEstablished = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem assistantLiceityGate_blocked (generalDelegation : Bool) (pastorPermissionPossible : Bool) (pastorPermission : Bool) :
    assistantLiceityGate false generalDelegation pastorPermissionPossible pastorPermission = false := by
  cases generalDelegation <;> cases pastorPermissionPossible <;> cases pastorPermission <;> decide

/-- Sufficient local test: fixing freeStatusEstablished = true, pastorPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem assistantLiceityGate_sufficient (generalDelegation : Bool) (pastorPermissionPossible : Bool) :
    assistantLiceityGate true generalDelegation pastorPermissionPossible true = true := by
  cases generalDelegation <;> cases pastorPermissionPossible <;> decide

end CanonLaw.BookIV.Canon1114
