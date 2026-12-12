import Std

namespace CanonLaw.BookII.Canon496

/- Canon 496: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Approval by diocesan bishop, conference norms separate. -/
def statutesApprovalGate (presbyteralCouncilStatutes : Bool) (bishopApproval : Bool) : Bool :=
  (presbyteralCouncilStatutes && bishopApproval)

/-- Sufficient local test: fixing bishopApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem statutesApprovalGate_blocked (presbyteralCouncilStatutes : Bool) :
    statutesApprovalGate presbyteralCouncilStatutes false = false := by
  cases presbyteralCouncilStatutes <;> decide

end CanonLaw.BookII.Canon496
