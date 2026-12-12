import Std

namespace CanonLaw.BookI.Canon25

/- Canon 25: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann23-28_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Capacity and legislative intent necessary; not alone sufficient. -/
def customIntentGate (communityCapable : Bool) (intentionLaw : Bool) : Bool :=
  (communityCapable && intentionLaw)

/-- Sufficient local test: fixing intentionLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem customIntentGate_blocked (communityCapable : Bool) :
    customIntentGate communityCapable false = false := by
  cases communityCapable <;> decide

/-- Community must actually observe the custom with legislative intent. -/
def observanceGate (communityCapable : Bool) (observedWithIntent : Bool) : Bool :=
  (communityCapable && observedWithIntent)

/-- Sufficient local test: fixing observedWithIntent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem observanceGate_blocked (communityCapable : Bool) :
    observanceGate communityCapable false = false := by
  cases communityCapable <;> decide

end CanonLaw.BookI.Canon25
