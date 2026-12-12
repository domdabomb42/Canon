import Std

namespace CanonLaw.BookIV.Canon1211

/- Canon 1211: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No worship until repair by penitential rite. -/
def worshipSuspensionGate (graveInjury : Bool) (scandal : Bool) (ordinaryJudgment : Bool) (noPenitentialRepair : Bool) : Bool :=
  (graveInjury && scandal && ordinaryJudgment && noPenitentialRepair)

/-- Sufficient local test: fixing noPenitentialRepair = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem worshipSuspensionGate_blocked (graveInjury : Bool) (scandal : Bool) (ordinaryJudgment : Bool) :
    worshipSuspensionGate graveInjury scandal ordinaryJudgment false = false := by
  cases graveInjury <;> cases scandal <;> cases ordinaryJudgment <;> decide

end CanonLaw.BookIV.Canon1211
