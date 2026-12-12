import Std

namespace CanonLaw.BookIV.Canon1196

/- Canon 1196: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Dispensation conditions. -/
def privateVowDispensationGate (competentDispenser : Bool) (justCause : Bool) (noInjuryAcquiredRight : Bool) : Bool :=
  (competentDispenser && justCause && noInjuryAcquiredRight)

/-- Sufficient local test: fixing noInjuryAcquiredRight = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateVowDispensationGate_blocked (competentDispenser : Bool) (justCause : Bool) :
    privateVowDispensationGate competentDispenser justCause false = false := by
  cases competentDispenser <;> cases justCause <;> decide

/-- maini1: Specific competence subject to third-party rights. -/
def ordinaryPastorPrivateVowDispensation (ordinaryOrPastor : Bool) (subjectOrTraveler : Bool) (justCause : Bool) (acquiredRightInjured : Bool) : Bool :=
  (ordinaryOrPastor && subjectOrTraveler && justCause && (!acquiredRightInjured))

/-- Sufficient local test: fixing acquiredRightInjured = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryPastorPrivateVowDispensation_blocked (ordinaryOrPastor : Bool) (subjectOrTraveler : Bool) (justCause : Bool) :
    ordinaryPastorPrivateVowDispensation ordinaryOrPastor subjectOrTraveler justCause true = false := by
  cases ordinaryOrPastor <;> cases subjectOrTraveler <;> cases justCause <;> decide

/-- maini2: Specific competence with personal scope. -/
def religiousSuperiorPrivateVowDispensation (clericalPontificalSuperior : Bool) (memberNoviceOrResident : Bool) (justCause : Bool) (acquiredRightInjured : Bool) : Bool :=
  (clericalPontificalSuperior && memberNoviceOrResident && justCause && (!acquiredRightInjured))

/-- Sufficient local test: fixing acquiredRightInjured = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousSuperiorPrivateVowDispensation_blocked (clericalPontificalSuperior : Bool) (memberNoviceOrResident : Bool) (justCause : Bool) :
    religiousSuperiorPrivateVowDispensation clericalPontificalSuperior memberNoviceOrResident justCause true = false := by
  cases clericalPontificalSuperior <;> cases memberNoviceOrResident <;> cases justCause <;> decide

/-- maini3: Delegated competence subject to same limitations. -/
def delegatedPrivateVowDispensation (delegatedBySeeOrOrdinary : Bool) (justCause : Bool) (acquiredRightInjured : Bool) : Bool :=
  (delegatedBySeeOrOrdinary && justCause && (!acquiredRightInjured))

/-- Sufficient local test: fixing acquiredRightInjured = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem delegatedPrivateVowDispensation_blocked (delegatedBySeeOrOrdinary : Bool) (justCause : Bool) :
    delegatedPrivateVowDispensation delegatedBySeeOrOrdinary justCause true = false := by
  cases delegatedBySeeOrOrdinary <;> cases justCause <;> decide

end CanonLaw.BookIV.Canon1196
