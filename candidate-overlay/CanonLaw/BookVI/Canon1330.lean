import Std

namespace CanonLaw.BookVI.Canon1330

/- Canon 1330: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No completed offence absent actual perception. -/
def manifestationOffenceNotCompleted (manifestationOffence : Bool) (noOnePerceived : Bool) : Bool :=
  (manifestationOffence && noOnePerceived)

/-- Sufficient local test: fixing noOnePerceived = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem manifestationOffenceNotCompleted_blocked (manifestationOffence : Bool) :
    manifestationOffenceNotCompleted manifestationOffence false = false := by
  cases manifestationOffence <;> decide

end CanonLaw.BookVI.Canon1330
