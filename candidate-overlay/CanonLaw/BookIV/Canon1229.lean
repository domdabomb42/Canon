import Std

namespace CanonLaw.BookIV.Canon1229

/- Canon 1229: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Reserved to worship. -/
def domesticUseBar (oratoryOrPrivateChapel : Bool) (domesticUse : Bool) : Bool :=
  (oratoryOrPrivateChapel && domesticUse)

/-- Sufficient local test: fixing domesticUse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem domesticUseBar_blocked (oratoryOrPrivateChapel : Bool) :
    domesticUseBar oratoryOrPrivateChapel false = false := by
  cases oratoryOrPrivateChapel <;> decide

end CanonLaw.BookIV.Canon1229
