import Std

namespace CanonLaw.BookII.Canon461

/- Canon 461: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: consultative prerequisite. -/
def synodConvocationDuty (bishopJudgesCircumstancesSuitable : Bool) (presbyteralCouncilHeard : Bool) : Bool :=
  (bishopJudgesCircumstancesSuitable && presbyteralCouncilHeard)

/-- Sufficient local test: fixing presbyteralCouncilHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodConvocationDuty_blocked (bishopJudgesCircumstancesSuitable : Bool) :
    synodConvocationDuty bishopJudgesCircumstancesSuitable false = false := by
  cases bishopJudgesCircumstancesSuitable <;> decide

/-- [p2] One synod for multiple dioceses is permissible. -/
def jointDiocesanSynodGate (bishop : Bool) (multipleDiocesesEntrusted : Bool) : Bool :=
  (bishop && multipleDiocesesEntrusted)

/-- Sufficient local test: fixing multipleDiocesesEntrusted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem jointDiocesanSynodGate_blocked (bishop : Bool) :
    jointDiocesanSynodGate bishop false = false := by
  cases bishop <;> decide

end CanonLaw.BookII.Canon461
