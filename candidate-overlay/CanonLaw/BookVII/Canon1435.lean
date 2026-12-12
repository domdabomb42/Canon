import Std

namespace CanonLaw.BookVII.Canon1435

/- Canon 1435: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Qualification gate for appointment. -/
def promoterDefenderQualification (goodReputation : Bool) (canonLawDegree : Bool) (prudence : Bool) (zealJustice : Bool) : Bool :=
  (goodReputation && canonLawDegree && prudence && zealJustice)

/-- Sufficient local test: fixing zealJustice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promoterDefenderQualification_blocked (goodReputation : Bool) (canonLawDegree : Bool) (prudence : Bool) :
    promoterDefenderQualification goodReputation canonLawDegree prudence false = false := by
  cases goodReputation <;> cases canonLawDegree <;> cases prudence <;> decide

/-- Qualification and competent appointment for promoter and defender. -/
def bishopOfficialAppointmentGate (bishop : Bool) (clericOrLay : Bool) (goodReputation : Bool) (doctorateOrLicentiate : Bool) (prudent : Bool) (zealousForJustice : Bool) : Bool :=
  (bishop && clericOrLay && goodReputation && doctorateOrLicentiate && prudent && zealousForJustice)

/-- Sufficient local test: fixing zealousForJustice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopOfficialAppointmentGate_blocked (bishop : Bool) (clericOrLay : Bool) (goodReputation : Bool) (doctorateOrLicentiate : Bool) (prudent : Bool) :
    bishopOfficialAppointmentGate bishop clericOrLay goodReputation doctorateOrLicentiate prudent false = false := by
  cases bishop <;> cases clericOrLay <;> cases goodReputation <;> cases doctorateOrLicentiate <;> cases prudent <;> decide

end CanonLaw.BookVII.Canon1435
