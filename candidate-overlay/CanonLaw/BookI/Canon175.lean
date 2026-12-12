import Std

namespace CanonLaw.BookI.Canon175

/- Canon 175: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Return of electoral right after compromise ends. -/
def compromiseCeases (revokedBeforeAction : Bool) (conditionUnfulfilled : Bool) (nullElection : Bool) : Bool :=
  (revokedBeforeAction || conditionUnfulfilled || nullElection)

/-- Sufficient local test: fixing nullElection = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem compromiseCeases_sufficient (revokedBeforeAction : Bool) (conditionUnfulfilled : Bool) :
    compromiseCeases revokedBeforeAction conditionUnfulfilled true = true := by
  cases revokedBeforeAction <;> cases conditionUnfulfilled <;> decide

/-- Return of vote right after cessation; enumerate grounds in existing compromiseCeases. -/
def electoralRightReturns (compromiseCeased : Bool) : Bool :=
  compromiseCeased

end CanonLaw.BookI.Canon175
