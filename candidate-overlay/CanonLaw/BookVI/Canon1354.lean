import Std

namespace CanonLaw.BookVI.Canon1354

/- Canon 1354: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: additional remission competence subject to reservation. -/
def remissionPowerRoute (canDispensePenalLaw : Bool) (canExcusePenalPrecept : Bool) : Bool :=
  (canDispensePenalLaw || canExcusePenalPrecept)

/-- Sufficient local test: fixing canExcusePenalPrecept = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem remissionPowerRoute_sufficient (canDispensePenalLaw : Bool) :
    remissionPowerRoute canDispensePenalLaw true = true := by
  cases canDispensePenalLaw <;> decide

/-- Instrument may confer remission power. -/
def additionalRemissionGrantRoute (lawOrPreceptEstablishesPenalty : Bool) (grantsRemissionPower : Bool) : Bool :=
  (lawOrPreceptEstablishesPenalty && grantsRemissionPower)

/-- Sufficient local test: fixing grantsRemissionPower = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalRemissionGrantRoute_blocked (lawOrPreceptEstablishesPenalty : Bool) :
    additionalRemissionGrantRoute lawOrPreceptEstablishesPenalty false = false := by
  cases lawOrPreceptEstablishesPenalty <;> decide

/-- Strict interpretation of reservation. -/
def reservationStrictInterpretationDuty (apostolicSeeReservesRemission : Bool) : Bool :=
  apostolicSeeReservesRemission

end CanonLaw.BookVI.Canon1354
