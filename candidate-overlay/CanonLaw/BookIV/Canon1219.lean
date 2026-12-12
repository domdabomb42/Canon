import Std

namespace CanonLaw.BookIV.Canon1219

/- Canon 1219: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Acts of worship permitted subject to rights. -/
def worshipGate (legitimatelyDedicatedOrBlessed : Bool) (parochialRightsRespected : Bool) : Bool :=
  (legitimatelyDedicatedOrBlessed && parochialRightsRespected)

/-- Sufficient local test: fixing parochialRightsRespected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem worshipGate_blocked (legitimatelyDedicatedOrBlessed : Bool) :
    worshipGate legitimatelyDedicatedOrBlessed false = false := by
  cases legitimatelyDedicatedOrBlessed <;> decide

end CanonLaw.BookIV.Canon1219
