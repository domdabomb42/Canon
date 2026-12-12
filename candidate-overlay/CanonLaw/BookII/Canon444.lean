import Std

namespace CanonLaw.BookII.Canon444

/- Canon 444: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: proxy has consultative vote only. -/
def proxyPermissionGate (calledToCouncil : Bool) (deliberativeVote : Bool) (justImpediment : Bool) : Bool :=
  (calledToCouncil && deliberativeVote && justImpediment)

/-- Sufficient local test: fixing justImpediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proxyPermissionGate_blocked (calledToCouncil : Bool) (deliberativeVote : Bool) :
    proxyPermissionGate calledToCouncil deliberativeVote false = false := by
  cases calledToCouncil <;> cases deliberativeVote <;> decide

/-- [p1] Notify president if impeded. -/
def councilAttendanceDuty (calledToParticularCouncil : Bool) (justImpediment : Bool) : Bool :=
  (calledToParticularCouncil && (!justImpediment))

/-- Sufficient local test: fixing justImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem councilAttendanceDuty_blocked (calledToParticularCouncil : Bool) :
    councilAttendanceDuty calledToParticularCouncil true = false := by
  cases calledToParticularCouncil <;> decide

end CanonLaw.BookII.Canon444
