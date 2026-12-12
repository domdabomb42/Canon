import Std

namespace CanonLaw.BookVII.Canon1588

/- Canon 1588: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Oral or written submission. -/
def incidentalSubmissionGate (competentPrincipalJudge : Bool) (connectionIndicated : Bool) : Bool :=
  (competentPrincipalJudge && connectionIndicated)

/-- Sufficient local test: fixing connectionIndicated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incidentalSubmissionGate_blocked (competentPrincipalJudge : Bool) :
    incidentalSubmissionGate competentPrincipalJudge false = false := by
  cases competentPrincipalJudge <;> decide

/-- Either oral or written submission. -/
def incidentalSubmissionMode (competentPrincipalJudge : Bool) (connectionIndicated : Bool) (written : Bool) (oral : Bool) : Bool :=
  (competentPrincipalJudge && connectionIndicated && (written || oral))

/-- Sufficient local test: fixing connectionIndicated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incidentalSubmissionMode_blocked (competentPrincipalJudge : Bool) (written : Bool) (oral : Bool) :
    incidentalSubmissionMode competentPrincipalJudge false written oral = false := by
  cases competentPrincipalJudge <;> cases written <;> cases oral <;> decide

/-- Sufficient local test: fixing competentPrincipalJudge = true, connectionIndicated = true, oral = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incidentalSubmissionMode_sufficient (written : Bool) :
    incidentalSubmissionMode true true written true = true := by
  cases written <;> decide

end CanonLaw.BookVII.Canon1588
