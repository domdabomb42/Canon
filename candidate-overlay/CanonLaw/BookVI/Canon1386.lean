import Std

namespace CanonLaw.BookVI.Canon1386

/- Canon 1386: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: reserved automatic excommunication ground; indirect violation distinct. -/
def directSealViolationGround (confessor : Bool) (directSealViolation : Bool) : Bool :=
  (confessor && directSealViolation)

/-- Sufficient local test: fixing directSealViolation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem directSealViolationGround_blocked (confessor : Bool) :
    directSealViolationGround confessor false = false := by
  cases confessor <;> decide

/-- Penalty according to gravity, not direct-violation automatic excommunication. -/
def indirectSealViolationGround (confessor : Bool) (indirectSealViolation : Bool) : Bool :=
  (confessor && indirectSealViolation)

/-- Sufficient local test: fixing indirectSealViolation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem indirectSealViolationGround_blocked (confessor : Bool) :
    indirectSealViolationGround confessor false = false := by
  cases confessor <;> decide

/-- Just penalty, excommunication possible. -/
def confessionSecretViolationGround (interpreterOrOther983p2Person : Bool) (violatesSecret : Bool) : Bool :=
  (interpreterOrOther983p2Person && violatesSecret)

/-- Sufficient local test: fixing violatesSecret = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confessionSecretViolationGround_blocked (interpreterOrOther983p2Person : Bool) :
    confessionSecretViolationGround interpreterOrOther983p2Person false = false := by
  cases interpreterOrOther983p2Person <;> decide

/-- Latin requires malice for disclosure; distinguish recording and disclosure. -/
def confessionRecordingDisclosureGround (realOrSimulatedSacramentalConfession : Bool) (technicalRecording : Bool) (maliciousSocialDisclosure : Bool) : Bool :=
  (realOrSimulatedSacramentalConfession && (technicalRecording || maliciousSocialDisclosure))

/-- Sufficient local test: fixing realOrSimulatedSacramentalConfession = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confessionRecordingDisclosureGround_blocked (technicalRecording : Bool) (maliciousSocialDisclosure : Bool) :
    confessionRecordingDisclosureGround false technicalRecording maliciousSocialDisclosure = false := by
  cases technicalRecording <;> cases maliciousSocialDisclosure <;> decide

/-- Sufficient local test: fixing realOrSimulatedSacramentalConfession = true, maliciousSocialDisclosure = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confessionRecordingDisclosureGround_sufficient (technicalRecording : Bool) :
    confessionRecordingDisclosureGround true technicalRecording true = true := by
  cases technicalRecording <;> decide

end CanonLaw.BookVI.Canon1386
