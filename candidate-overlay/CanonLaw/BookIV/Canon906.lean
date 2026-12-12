import Std

namespace CanonLaw.BookIV.Canon906

/- Canon 906: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No celebration without participation unless just and reasonable cause. -/
def solitaryCelebrationGate (faithfulParticipates : Bool) (justReasonableCause : Bool) : Bool :=
  (faithfulParticipates || justReasonableCause)

/-- Sufficient local test: fixing justReasonableCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem solitaryCelebrationGate_sufficient (faithfulParticipates : Bool) :
    solitaryCelebrationGate faithfulParticipates true = true := by
  cases faithfulParticipates <;> decide

end CanonLaw.BookIV.Canon906
