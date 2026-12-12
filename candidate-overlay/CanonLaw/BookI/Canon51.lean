import Std

namespace CanonLaw.BookI.Canon51

/- Canon 51: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Writing and summary reasons for decisions; no automatic nullity inference. -/
def formSatisfied (written : Bool) (decision : Bool) (reasonsSummarized : Bool) : Bool :=
  (written && ((!decision) || reasonsSummarized))

/-- Sufficient local test: fixing written = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem formSatisfied_blocked (decision : Bool) (reasonsSummarized : Bool) :
    formSatisfied false decision reasonsSummarized = false := by
  cases decision <;> cases reasonsSummarized <;> decide

/-- Sufficient local test: fixing written = true, reasonsSummarized = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem formSatisfied_sufficient (decision : Bool) :
    formSatisfied true decision true = true := by
  cases decision <;> decide

end CanonLaw.BookI.Canon51
