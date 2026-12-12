import Std

namespace CanonLaw.BookI.Canon23

/- Canon 23: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann23-28_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Legislative approval under following canons, not necessarily express approval. -/
def customForceGate (faithfulCommunity : Bool) (approvedAccordingToLaw : Bool) : Bool :=
  (faithfulCommunity && approvedAccordingToLaw)

/-- Sufficient local test: fixing approvedAccordingToLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem customForceGate_blocked (faithfulCommunity : Bool) :
    customForceGate faithfulCommunity false = false := by
  cases faithfulCommunity <;> decide

end CanonLaw.BookI.Canon23
