import Std

namespace CanonLaw.BookVII.Canon1550

/- Canon 1550: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2 item 2: even penitent request does not permit evidence. -/
def confessionWitnessIncapacity (knowledgeFromSacramentalConfession : Bool) : Bool :=
  knowledgeFromSacramentalConfession

/-- p1: Ordinary bar to testimony; judicial expediency decree allows hearing, not automatically full probative capacity. -/
def ordinaryWitnessExclusion (age : Nat) (limitedMentalCapacity : Bool) : Bool :=
  ((decide (age < 14)) || limitedMentalCapacity)

/-- p1: Permission to hear under §1; no override of §2. -/
def exceptionalHearingPermission (ordinarilyExcluded : Bool) (decreeDeclaresExpedient : Bool) : Bool :=
  (ordinarilyExcluded && decreeDeclaresExpedient)

/-- Sufficient local test: fixing decreeDeclaresExpedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exceptionalHearingPermission_blocked (ordinarilyExcluded : Bool) :
    exceptionalHearingPermission ordinarilyExcluded false = false := by
  cases ordinarilyExcluded <;> decide

/-- p2i1: Statutory incapacity in same case. -/
def caseParticipantWitnessIncapacity (party : Bool) (representative : Bool) (judge : Bool) (judicialAssistant : Bool) (advocate : Bool) (assistedPartyInSameCase : Bool) : Bool :=
  (party || representative || judge || judicialAssistant || advocate || assistedPartyInSameCase)

/-- Sufficient local test: fixing assistedPartyInSameCase = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem caseParticipantWitnessIncapacity_sufficient (party : Bool) (representative : Bool) (judge : Bool) (judicialAssistant : Bool) (advocate : Bool) :
    caseParticipantWitnessIncapacity party representative judge judicialAssistant advocate true = true := by
  cases party <;> cases representative <;> cases judge <;> cases judicialAssistant <;> cases advocate <;> decide

/-- p2i2: Absolute incapacity even if penitent requests disclosure. -/
def priestConfessionalTestimonyBar (priest : Bool) (knowledgeFromConfession : Bool) : Bool :=
  (priest && knowledgeFromConfession)

/-- Sufficient local test: fixing knowledgeFromConfession = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priestConfessionalTestimonyBar_blocked (priest : Bool) :
    priestConfessionalTestimonyBar priest false = false := by
  cases priest <;> decide

/-- p2i2: Information acquired on occasion of confession inadmissible even as indication, regardless of recipient. -/
def confessionInformationEvidenceBar (learnedOnOccasionOfConfession : Bool) : Bool :=
  learnedOnOccasionOfConfession

/-- Process participants excluded; case-specific role assumed. -/
def participantWitnessIncapacity (party : Bool) (representative : Bool) (judge : Bool) (assistant : Bool) (advocate : Bool) (otherCaseAssistant : Bool) : Bool :=
  (party || representative || judge || assistant || advocate || otherCaseAssistant)

/-- Sufficient local test: fixing otherCaseAssistant = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem participantWitnessIncapacity_sufficient (party : Bool) (representative : Bool) (judge : Bool) (assistant : Bool) (advocate : Bool) :
    participantWitnessIncapacity party representative judge assistant advocate true = true := by
  cases party <;> cases representative <;> cases judge <;> cases assistant <;> cases advocate <;> decide

/-- Such knowledge cannot even serve as indication of truth. -/
def confessionOccasionNoIndicium (heardOnOccasionOfConfession : Bool) : Bool :=
  heardOnOccasionOfConfession

end CanonLaw.BookVII.Canon1550
