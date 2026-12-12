import Std

namespace CanonLaw.BookVII.Canon1567

/- Canon 1567: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: recording route with signature if possible. -/
def recordingGate (recordingAllowed : Bool) (responsesTranscribed : Bool) : Bool :=
  (recordingAllowed && responsesTranscribed)

/-- Sufficient local test: fixing responsesTranscribed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recordingGate_blocked (recordingAllowed : Bool) :
    recordingGate recordingAllowed false = false := by
  cases recordingAllowed <;> decide

/-- p1: Prompt verbatim record on directly relevant matters. -/
def notaryImmediateExactRecordDuty (witnessResponse : Bool) : Bool :=
  witnessResponse

/-- Sign transcribed responses if possible. -/
def recordedResponseSignatureDuty (recordingUsed : Bool) (signaturePossible : Bool) : Bool :=
  (recordingUsed && signaturePossible)

/-- Sufficient local test: fixing signaturePossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recordedResponseSignatureDuty_blocked (recordingUsed : Bool) :
    recordedResponseSignatureDuty recordingUsed false = false := by
  cases recordingUsed <;> decide

end CanonLaw.BookVII.Canon1567
