import Std

namespace CanonLaw.BookI.Canon177

/- Canon 177: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: election ineffective when response deadline has passed; timing classified as useful days. -/
def electionNoEffect (notified : Bool) (usefulDays : Nat) (response : Bool) : Bool :=
  (notified && (decide (usefulDays > 8)) && (!response))

/-- §2: refusal loses rights deriving from election, later acceptance does not restore. -/
def rightsLost (declined : Bool) : Bool :=
  declined

/-- §1: immediate communication of election to elected person. -/
def notificationDuty (electionCompleted : Bool) : Bool :=
  electionCompleted

/-- §2: loss of prior rights does not bar new election. -/
def reelectionPossible (electedDidNotAccept : Bool) : Bool :=
  electedDidNotAccept

/-- §2: new election within month after notice, canonical time external. -/
def newElectionDuty (groupNotifiedNonacceptance : Bool) : Bool :=
  groupNotifiedNonacceptance

end CanonLaw.BookI.Canon177
