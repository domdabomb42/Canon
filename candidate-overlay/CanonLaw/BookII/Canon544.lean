import Std

namespace CanonLaw.BookII.Canon544

/- Canon 544: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No vacancy caused solely by individual loss; other grounds separate. -/
def groupContinuity (inSolidumParish : Bool) (individualMemberCeases : Bool) : Bool :=
  (inSolidumParish && individualMemberCeases)

/-- Sufficient local test: fixing individualMemberCeases = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem groupContinuity_blocked (inSolidumParish : Bool) :
    groupContinuity inSolidumParish false = false := by
  cases inSolidumParish <;> decide

end CanonLaw.BookII.Canon544
