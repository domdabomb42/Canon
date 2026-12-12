import Std

namespace CanonLaw.BookIV.Canon969

/- Canon 969: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: competence to grant confession faculty to presbyters. -/
def localOrdinaryGrantCompetence (localOrdinary : Bool) (presbyter : Bool) : Bool :=
  (localOrdinary && presbyter)

/-- Sufficient local test: fixing presbyter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localOrdinaryGrantCompetence_blocked (localOrdinary : Bool) :
    localOrdinaryGrantCompetence localOrdinary false = false := by
  cases localOrdinary <;> decide

/-- p2: Grant route for confession faculty. -/
def religiousSuperiorGrantFaculty (competentSuperior968p2 : Bool) (priestRecipient : Bool) (subjectOrResident : Bool) : Bool :=
  (competentSuperior968p2 && priestRecipient && subjectOrResident)

/-- Sufficient local test: fixing subjectOrResident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousSuperiorGrantFaculty_blocked (competentSuperior968p2 : Bool) (priestRecipient : Bool) :
    religiousSuperiorGrantFaculty competentSuperior968p2 priestRecipient false = false := by
  cases competentSuperior968p2 <;> cases priestRecipient <;> decide

/-- Use of faculty by religious priest; general grant competence separate. -/
def religiousPriestFacultyUseGate (religiousPriest : Bool) (superiorPermissionAtLeastPresumed : Bool) : Bool :=
  (religiousPriest && superiorPermissionAtLeastPresumed)

/-- Sufficient local test: fixing superiorPermissionAtLeastPresumed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousPriestFacultyUseGate_blocked (religiousPriest : Bool) :
    religiousPriestFacultyUseGate religiousPriest false = false := by
  cases religiousPriest <;> decide

end CanonLaw.BookIV.Canon969
