import Std

namespace CanonLaw.BookII.Canon404

/- Canon 404: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1,3: possession ceremony fragment. -/
def coadjutorPossessionGate (letterShownToBishop : Bool) (letterShownToConsultors : Bool) (chancellorPresent : Bool) (bishopCompletelyImpeded : Bool) : Bool :=
  (letterShownToConsultors && chancellorPresent && (letterShownToBishop || bishopCompletelyImpeded))

/-- Sufficient local test: fixing chancellorPresent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem coadjutorPossessionGate_blocked (letterShownToBishop : Bool) (letterShownToConsultors : Bool) (bishopCompletelyImpeded : Bool) :
    coadjutorPossessionGate letterShownToBishop letterShownToConsultors false bishopCompletelyImpeded = false := by
  cases letterShownToBishop <;> cases letterShownToConsultors <;> cases bishopCompletelyImpeded <;> decide

/-- Sufficient local test: fixing letterShownToConsultors = true, chancellorPresent = true, bishopCompletelyImpeded = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem coadjutorPossessionGate_sufficient (letterShownToBishop : Bool) :
    coadjutorPossessionGate letterShownToBishop true true true = true := by
  cases letterShownToBishop <;> decide

/-- [p2] Ordinary auxiliary possession procedure. -/
def auxiliaryPossessionGate (letterShownToDiocesanBishop : Bool) (chancellorPresent : Bool) (eventRecorded : Bool) : Bool :=
  (letterShownToDiocesanBishop && chancellorPresent && eventRecorded)

/-- Sufficient local test: fixing eventRecorded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem auxiliaryPossessionGate_blocked (letterShownToDiocesanBishop : Bool) (chancellorPresent : Bool) :
    auxiliaryPossessionGate letterShownToDiocesanBishop chancellorPresent false = false := by
  cases letterShownToDiocesanBishop <;> cases chancellorPresent <;> decide

/-- [p3] Alternative when bishop entirely impeded. -/
def impededBishopPossessionAlternative (coadjutorOrAuxiliary : Bool) (bishopCompletelyImpeded : Bool) (letterShownConsultors : Bool) (chancellorPresent : Bool) : Bool :=
  (coadjutorOrAuxiliary && bishopCompletelyImpeded && letterShownConsultors && chancellorPresent)

/-- Sufficient local test: fixing chancellorPresent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem impededBishopPossessionAlternative_blocked (coadjutorOrAuxiliary : Bool) (bishopCompletelyImpeded : Bool) (letterShownConsultors : Bool) :
    impededBishopPossessionAlternative coadjutorOrAuxiliary bishopCompletelyImpeded letterShownConsultors false = false := by
  cases coadjutorOrAuxiliary <;> cases bishopCompletelyImpeded <;> cases letterShownConsultors <;> decide

end CanonLaw.BookII.Canon404
