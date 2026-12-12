import Std

namespace CanonLaw.BookVII.Canon1499

/- Canon 1499: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Judge may require damages undertaking if claimed right not proved. -/
def securityForDamagesGate (judgeGrantsSequestrationOrRestraint : Bool) : Bool :=
  judgeGrantsSequestrationOrRestraint

/-- Judge may impose advance obligation to compensate if claim ultimately not proved; actual duty depends on order and outcome. -/
def conditionalDamageSecurityPermission (sequestrationOrRestraint : Bool) (proposedAdvanceCondition : Bool) : Bool :=
  (sequestrationOrRestraint && proposedAdvanceCondition)

/-- Sufficient local test: fixing proposedAdvanceCondition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conditionalDamageSecurityPermission_blocked (sequestrationOrRestraint : Bool) :
    conditionalDamageSecurityPermission sequestrationOrRestraint false = false := by
  cases sequestrationOrRestraint <;> decide

end CanonLaw.BookVII.Canon1499
