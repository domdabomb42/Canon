import Std

namespace CanonLaw.BookVII.Canon1593

/- Canon 1593: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: complaint of nullity route. -/
def absentPartyNullityChallengeGate (legitimateImpedimentProved : Bool) (noFaultForNotDisclosing : Bool) : Bool :=
  (legitimateImpedimentProved && noFaultForNotDisclosing)

/-- Sufficient local test: fixing noFaultForNotDisclosing = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absentPartyNullityChallengeGate_blocked (legitimateImpedimentProved : Bool) :
    absentPartyNullityChallengeGate legitimateImpedimentProved false = false := by
  cases legitimateImpedimentProved <;> decide

/-- p1: Late participation subject to proof rules. -/
def lateRespondentProofGate (respondentReturns : Bool) (beforeDecision : Bool) (subjectTo1600 : Bool) : Bool :=
  (respondentReturns && beforeDecision && subjectTo1600)

/-- Sufficient local test: fixing subjectTo1600 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lateRespondentProofGate_blocked (respondentReturns : Bool) (beforeDecision : Bool) :
    lateRespondentProofGate respondentReturns beforeDecision false = false := by
  cases respondentReturns <;> cases beforeDecision <;> decide

/-- Challenge generally possible, subject to appeal rules; special nullity grounds separate. -/
def absentRespondentChallengePermission (respondentAbsentBeforeDecision : Bool) : Bool :=
  respondentAbsentBeforeDecision

end CanonLaw.BookVII.Canon1593
