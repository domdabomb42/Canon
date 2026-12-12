import Std

namespace CanonLaw.BookV.Canon1272

/- Canon 1272: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Gradual transfer route. -/
def beneficeTransferNormGate (beneficesRemain : Bool) (conferenceNorms : Bool) (apostolicApproval : Bool) : Bool :=
  (beneficesRemain && conferenceNorms && apostolicApproval)

/-- Sufficient local test: fixing apostolicApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem beneficeTransferNormGate_blocked (beneficesRemain : Bool) (conferenceNorms : Bool) :
    beneficeTransferNormGate beneficesRemain conferenceNorms false = false := by
  cases beneficesRemain <;> cases conferenceNorms <;> decide

end CanonLaw.BookV.Canon1272
