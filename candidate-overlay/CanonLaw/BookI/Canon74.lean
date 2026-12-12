import Std

namespace CanonLaw.BookI.Canon74

/- Canon 74: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Orally granted favor may be used in internal forum. -/
def internalUsePermitted (oralFavor : Bool) : Bool :=
  oralFavor

/-- Duty to prove favor in external forum when legitimately requested. -/
def externalProofRequired (oralFavor : Bool) (legitimateRequest : Bool) : Bool :=
  (oralFavor && legitimateRequest)

/-- Sufficient local test: fixing legitimateRequest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalProofRequired_blocked (oralFavor : Bool) :
    externalProofRequired oralFavor false = false := by
  cases oralFavor <;> decide

end CanonLaw.BookI.Canon74
