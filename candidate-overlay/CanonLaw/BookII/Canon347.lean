import Std

namespace CanonLaw.BookII.Canon347

/- Canon 347: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: suspension of session and member functions. -/
def sessionMandateSuspended (convokedOrUnderway : Bool) (seeVacant : Bool) (successorDecision : Bool) : Bool :=
  (convokedOrUnderway && seeVacant && (!successorDecision))

/-- Sufficient local test: fixing successorDecision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sessionMandateSuspended_blocked (convokedOrUnderway : Bool) (seeVacant : Bool) :
    sessionMandateSuspended convokedOrUnderway seeVacant true = false := by
  cases convokedOrUnderway <;> cases seeVacant <;> decide

/-- [p1] End of assembly functions. -/
def assemblyMemberFunctionEnds (assemblyConcludedByPope : Bool) : Bool :=
  assemblyConcludedByPope

end CanonLaw.BookII.Canon347
