import Std

namespace CanonLaw.BookI.Canon148

/- Canon 148: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default identity of competent authority. -/
def provisionCompetence (erectChangeSuppressCompetence : Bool) (lawOtherwise : Bool) : Bool :=
  (erectChangeSuppressCompetence && (!lawOtherwise))

/-- Sufficient local test: fixing lawOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provisionCompetence_blocked (erectChangeSuppressCompetence : Bool) :
    provisionCompetence erectChangeSuppressCompetence true = false := by
  cases erectChangeSuppressCompetence <;> decide

end CanonLaw.BookI.Canon148
