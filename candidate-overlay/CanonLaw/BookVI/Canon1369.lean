import Std

namespace CanonLaw.BookVI.Canon1369

/- Canon 1369: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Statutory offence ground. -/
def profanationOffenceGround (sacredObject : Bool) (profaned : Bool) : Bool :=
  (sacredObject && profaned)

/-- Sufficient local test: fixing profaned = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem profanationOffenceGround_blocked (sacredObject : Bool) :
    profanationOffenceGround sacredObject false = false := by
  cases sacredObject <;> decide

end CanonLaw.BookVI.Canon1369
