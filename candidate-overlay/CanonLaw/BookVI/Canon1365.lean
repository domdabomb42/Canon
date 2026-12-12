import Std

namespace CanonLaw.BookVI.Canon1365

/- Canon 1365: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Statutory censure/deprivation ground. -/
def nonRetractionOffenceGround (condemnedDoctrineOrObstinateRejection : Bool) (competentWarning : Bool) (notRetracted : Bool) (not1364Case : Bool) : Bool :=
  (condemnedDoctrineOrObstinateRejection && competentWarning && notRetracted && not1364Case)

/-- Sufficient local test: fixing not1364Case = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonRetractionOffenceGround_blocked (condemnedDoctrineOrObstinateRejection : Bool) (competentWarning : Bool) (notRetracted : Bool) :
    nonRetractionOffenceGround condemnedDoctrineOrObstinateRejection competentWarning notRetracted false = false := by
  cases condemnedDoctrineOrObstinateRejection <;> cases competentWarning <;> cases notRetracted <;> decide

/-- Possible addition of listed expiatory penalties to censure and deprivation. -/
def doctrinalAdditionalExpiatoryGate (offence1365 : Bool) (gravityWarrantsAdditional : Bool) : Bool :=
  (offence1365 && gravityWarrantsAdditional)

/-- Sufficient local test: fixing gravityWarrantsAdditional = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem doctrinalAdditionalExpiatoryGate_blocked (offence1365 : Bool) :
    doctrinalAdditionalExpiatoryGate offence1365 false = false := by
  cases offence1365 <;> decide

end CanonLaw.BookVI.Canon1365
