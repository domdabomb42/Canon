import Std

namespace CanonLaw.BookIV.Canon1245

/- Canon 1245: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1244-1253_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Dispensation or commutation gate. -/
def pastorDispensationGate (pastor : Bool) (individualCase : Bool) (justCause : Bool) (bishopNormsObserved : Bool) : Bool :=
  (pastor && individualCase && justCause && bishopNormsObserved)

/-- Sufficient local test: fixing bishopNormsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorDispensationGate_blocked (pastor : Bool) (individualCase : Bool) (justCause : Bool) :
    pastorDispensationGate pastor individualCase justCause false = false := by
  cases pastor <;> cases individualCase <;> cases justCause <;> decide

/-- main: Separate superior competence. -/
def religiousSuperiorSacredDayDispensationGate (clericalPontificalSuperior : Bool) (subjectOrDayNightResident : Bool) (justCause : Bool) (bishopNorms : Bool) (individualCase : Bool) : Bool :=
  (clericalPontificalSuperior && subjectOrDayNightResident && justCause && bishopNorms && individualCase)

/-- Sufficient local test: fixing individualCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousSuperiorSacredDayDispensationGate_blocked (clericalPontificalSuperior : Bool) (subjectOrDayNightResident : Bool) (justCause : Bool) (bishopNorms : Bool) :
    religiousSuperiorSacredDayDispensationGate clericalPontificalSuperior subjectOrDayNightResident justCause bishopNorms false = false := by
  cases clericalPontificalSuperior <;> cases subjectOrDayNightResident <;> cases justCause <;> cases bishopNorms <;> decide

end CanonLaw.BookIV.Canon1245
