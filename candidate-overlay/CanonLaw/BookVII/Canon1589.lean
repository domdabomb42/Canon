import Std

namespace CanonLaw.BookVII.Canon1589

/- Canon 1589: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: admission assessment. -/
def incidentalAdmissionGate (questionHasFoundation : Bool) (connectedToPrincipal : Bool) : Bool :=
  (questionHasFoundation && connectedToPrincipal)

/-- Sufficient local test: fixing connectedToPrincipal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incidentalAdmissionGate_blocked (questionHasFoundation : Bool) :
    incidentalAdmissionGate questionHasFoundation false = false := by
  cases questionHasFoundation <;> decide

/-- p2: Reserve question for principal decision by decree. -/
def deferredIncidentalDecisionDecreeDuty (judgeDefersIncidentalQuestion : Bool) : Bool :=
  judgeDefersIncidentalQuestion

/-- Decide promptly foundation and connection; if admitted choose sentence or decree. -/
def promptIncidentalDecisionDuty (incidentalPetitionReceived : Bool) (partiesHeard : Bool) : Bool :=
  (incidentalPetitionReceived && partiesHeard)

/-- Sufficient local test: fixing partiesHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promptIncidentalDecisionDuty_blocked (incidentalPetitionReceived : Bool) :
    promptIncidentalDecisionDuty incidentalPetitionReceived false = false := by
  cases incidentalPetitionReceived <;> decide

end CanonLaw.BookVII.Canon1589
