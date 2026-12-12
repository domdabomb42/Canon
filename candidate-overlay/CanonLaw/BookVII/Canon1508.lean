import Std

namespace CanonLaw.BookVII.Canon1508

/- Canon 1508: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: exception to attachment until deposition. -/
def libellusAttachmentException (graveCause : Bool) (judgeOrdersDelayedDisclosure : Bool) : Bool :=
  (graveCause && judgeOrdersDelayedDisclosure)

/-- Sufficient local test: fixing judgeOrdersDelayedDisclosure = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem libellusAttachmentException_blocked (graveCause : Bool) :
    libellusAttachmentException graveCause false = false := by
  cases graveCause <;> decide

/-- p1: Immediate communication to respondent and others required to appear. -/
def immediateCitationCommunicationDuty (citationDecreeIssued : Bool) : Bool :=
  citationDecreeIssued

/-- p3: Citation to appropriate guardian, curator or special procurator. -/
def representativeCitationDuty (lacksFreeExerciseRights : Bool) (lacksFreeAdministration : Bool) : Bool :=
  (lacksFreeExerciseRights || lacksFreeAdministration)

/-- Sufficient local test: fixing lacksFreeAdministration = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem representativeCitationDuty_sufficient (lacksFreeExerciseRights : Bool) :
    representativeCitationDuty lacksFreeExerciseRights true = true := by
  cases lacksFreeExerciseRights <;> decide

/-- Only delay up to deposition is exceptional. -/
def petitionAttachmentDuty (citation : Bool) (graveCause : Bool) (judicialWithholding : Bool) (untilDeposition : Bool) : Bool :=
  (citation && (!(graveCause && judicialWithholding && untilDeposition)))

/-- Sufficient local test: fixing citation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem petitionAttachmentDuty_blocked (graveCause : Bool) (judicialWithholding : Bool) (untilDeposition : Bool) :
    petitionAttachmentDuty false graveCause judicialWithholding untilDeposition = false := by
  cases graveCause <;> cases judicialWithholding <;> cases untilDeposition <;> decide

/-- Sufficient local test: fixing citation = true, untilDeposition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem petitionAttachmentDuty_sufficient (graveCause : Bool) (judicialWithholding : Bool) :
    petitionAttachmentDuty true graveCause judicialWithholding false = true := by
  cases graveCause <;> cases judicialWithholding <;> decide

end CanonLaw.BookVII.Canon1508
