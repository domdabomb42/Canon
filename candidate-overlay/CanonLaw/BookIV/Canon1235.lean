import Std

namespace CanonLaw.BookIV.Canon1235

/- Canon 1235: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: fixed altar classification. -/
def fixedAltarClassification (attachedFloor : Bool) (immovable : Bool) : Bool :=
  (attachedFloor && immovable)

/-- Sufficient local test: fixing immovable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fixedAltarClassification_blocked (attachedFloor : Bool) :
    fixedAltarClassification attachedFloor false = false := by
  cases attachedFloor <;> decide

/-- p2: Recommendation, not universal validity condition. -/
def fixedChurchAltarPreference (church : Bool) : Bool :=
  church

end CanonLaw.BookIV.Canon1235
