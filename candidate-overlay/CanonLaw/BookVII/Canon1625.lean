import Std

namespace CanonLaw.BookVII.Canon1625

/- Canon 1625: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- May join complaint and appeal. -/
def joinedAppealComplaintGate (complaintOfNullity : Bool) (appeal : Bool) (withinAppealTime : Bool) : Bool :=
  (complaintOfNullity && appeal && withinAppealTime)

/-- Sufficient local test: fixing withinAppealTime = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem joinedAppealComplaintGate_blocked (complaintOfNullity : Bool) (appeal : Bool) :
    joinedAppealComplaintGate complaintOfNullity appeal false = false := by
  cases complaintOfNullity <;> cases appeal <;> decide

end CanonLaw.BookVII.Canon1625
