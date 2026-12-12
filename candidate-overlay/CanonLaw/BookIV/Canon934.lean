import Std

namespace CanonLaw.BookIV.Canon934

/- Canon 934: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §1 item 1: reservation in cathedral required. -/
def cathedralReservationDuty (cathedral : Bool) : Bool :=
  cathedral

/-- p1i1: Places where reservation is required. -/
def mandatoryReservationPlace (cathedralOrEquivalent : Bool) (parishChurch : Bool) (religiousHouseChurchOrOratory : Bool) : Bool :=
  (cathedralOrEquivalent || parishChurch || religiousHouseChurchOrOratory)

/-- Sufficient local test: fixing religiousHouseChurchOrOratory = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mandatoryReservationPlace_sufficient (cathedralOrEquivalent : Bool) (parishChurch : Bool) :
    mandatoryReservationPlace cathedralOrEquivalent parishChurch true = true := by
  cases cathedralOrEquivalent <;> cases parishChurch <;> decide

/-- p1i2: Permitted locations for reservation. -/
def optionalReservationPlace (bishopChapel : Bool) (otherChurchOrOratory : Bool) (ordinaryPermission : Bool) : Bool :=
  (bishopChapel || (otherChurchOrOratory && ordinaryPermission))

/-- Sufficient local test: fixing bishopChapel = false, ordinaryPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem optionalReservationPlace_blocked (otherChurchOrOratory : Bool) :
    optionalReservationPlace false otherChurchOrOratory false = false := by
  cases otherChurchOrOratory <;> decide

/-- Sufficient local test: fixing bishopChapel = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem optionalReservationPlace_sufficient (otherChurchOrOratory : Bool) (ordinaryPermission : Bool) :
    optionalReservationPlace true otherChurchOrOratory ordinaryPermission = true := by
  cases otherChurchOrOratory <;> cases ordinaryPermission <;> decide

/-- p2: Duty to have responsible caretaker. -/
def reservedEucharistCaretakerDuty (eucharistReserved : Bool) : Bool :=
  eucharistReserved

/-- p2: Mass at least twice monthly where possible. -/
def twiceMonthlyMassDuty (eucharistReserved : Bool) (possible : Bool) : Bool :=
  (eucharistReserved && possible)

/-- Sufficient local test: fixing possible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem twiceMonthlyMassDuty_blocked (eucharistReserved : Bool) :
    twiceMonthlyMassDuty eucharistReserved false = false := by
  cases eucharistReserved <;> decide

end CanonLaw.BookIV.Canon934
