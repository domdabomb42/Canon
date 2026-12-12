import Std

namespace CanonLaw.BookI.Canon55

/- Canon 55: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exceptional notice route; separate recording and signing duties, no automatic invalidity from their breach. -/
def deemedNotice (veryGraveObstacle : Bool) (readToAddressee : Bool) (notary : Bool) (witnesses : Nat) : Bool :=
  (veryGraveObstacle && readToAddressee && (notary || (decide (witnesses ≥ 2))))

/-- A record is to be made and all present sign after the exceptional reading. -/
def recordAndSignatureDuty (exceptionalReading : Bool) : Bool :=
  exceptionalReading

/-- Compliance with recording and signature requirements; does not establish validity. -/
def recordingCompliance (exceptionalReading : Bool) (recordMade : Bool) (allPresentSigned : Bool) : Bool :=
  (exceptionalReading && recordMade && allPresentSigned)

/-- Sufficient local test: fixing allPresentSigned = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recordingCompliance_blocked (exceptionalReading : Bool) (recordMade : Bool) :
    recordingCompliance exceptionalReading recordMade false = false := by
  cases exceptionalReading <;> cases recordMade <;> decide

end CanonLaw.BookI.Canon55
