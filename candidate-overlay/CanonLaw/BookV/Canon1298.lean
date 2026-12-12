import Std

namespace CanonLaw.BookV.Canon1298

/- Canon 1298: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Conflict-of-interest sale/lease condition. -/
def relatedPartyTransactionGate (littleValue : Bool) (notAdministratorOrRelativeThroughFourth : Bool) (specialWrittenPermission : Bool) : Bool :=
  (littleValue || notAdministratorOrRelativeThroughFourth || specialWrittenPermission)

/-- Sufficient local test: fixing specialWrittenPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem relatedPartyTransactionGate_sufficient (littleValue : Bool) (notAdministratorOrRelativeThroughFourth : Bool) :
    relatedPartyTransactionGate littleValue notAdministratorOrRelativeThroughFourth true = true := by
  cases littleValue <;> cases notAdministratorOrRelativeThroughFourth <;> decide

end CanonLaw.BookV.Canon1298
