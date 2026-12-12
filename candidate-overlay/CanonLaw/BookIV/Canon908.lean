import Std

namespace CanonLaw.BookIV.Canon908

/- Canon 908: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No concelebration with ministers outside full communion. -/
def concelebrationProhibition (catholicPriest : Bool) (nonFullCommunionMinister : Bool) : Bool :=
  (catholicPriest && nonFullCommunionMinister)

/-- Sufficient local test: fixing nonFullCommunionMinister = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem concelebrationProhibition_blocked (catholicPriest : Bool) :
    concelebrationProhibition catholicPriest false = false := by
  cases catholicPriest <;> decide

end CanonLaw.BookIV.Canon908
