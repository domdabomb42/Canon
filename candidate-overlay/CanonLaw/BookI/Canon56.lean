import Std

namespace CanonLaw.BookI.Canon56

/- Canon 56: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Deemed notification through unjustified failure/refusal. -/
def deemedNotice (properSummons : Bool) (absentOrRefusedSignature : Bool) (justCause : Bool) : Bool :=
  (properSummons && absentOrRefusedSignature && (!justCause))

/-- Sufficient local test: fixing justCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deemedNotice_blocked (properSummons : Bool) (absentOrRefusedSignature : Bool) :
    deemedNotice properSummons absentOrRefusedSignature true = false := by
  cases properSummons <;> cases absentOrRefusedSignature <;> decide

end CanonLaw.BookI.Canon56
