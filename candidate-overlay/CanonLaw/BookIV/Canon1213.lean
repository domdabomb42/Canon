import Std

namespace CanonLaw.BookIV.Canon1213

/- Canon 1213: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Free exercise of powers in sacred places. -/
def ecclesialAuthorityExercise (sacredPlace : Bool) (ecclesiasticalAuthority : Bool) : Bool :=
  (sacredPlace && ecclesiasticalAuthority)

/-- Sufficient local test: fixing ecclesiasticalAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecclesialAuthorityExercise_blocked (sacredPlace : Bool) :
    ecclesialAuthorityExercise sacredPlace false = false := by
  cases sacredPlace <;> decide

end CanonLaw.BookIV.Canon1213
