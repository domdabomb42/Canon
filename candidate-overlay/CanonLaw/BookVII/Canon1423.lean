import Std

namespace CanonLaw.BookVII.Canon1423

/- Canon 1423: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: common first instance tribunal. -/
def interdiocesanTribunalGate (bishopsAgree : Bool) (apostolicApproval : Bool) : Bool :=
  (bishopsAgree && apostolicApproval)

/-- Sufficient local test: fixing apostolicApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interdiocesanTribunalGate_blocked (bishopsAgree : Bool) :
    interdiocesanTribunalGate bishopsAgree false = false := by
  cases bishopsAgree <;> decide

/-- §2: general or restricted subject-matter scope. -/
def interdiocesanScopeGate (approvedInterdiocesanTribunal : Bool) (caseWithinAssignedScope : Bool) : Bool :=
  (approvedInterdiocesanTribunal && caseWithinAssignedScope)

/-- Sufficient local test: fixing caseWithinAssignedScope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interdiocesanScopeGate_blocked (approvedInterdiocesanTribunal : Bool) :
    interdiocesanScopeGate approvedInterdiocesanTribunal false = false := by
  cases approvedInterdiocesanTribunal <;> decide

end CanonLaw.BookVII.Canon1423
