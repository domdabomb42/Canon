import Std

namespace CanonLaw.BookIV.Canon967

/- Canon 967: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §2: exercise elsewhere unless local ordinary denied in particular case. -/
def habitualFacultyExternalGate (habitualFaculty : Bool) (localOrdinaryNotDenied : Bool) : Bool :=
  (habitualFaculty && localOrdinaryNotDenied)

/-- Sufficient local test: fixing localOrdinaryNotDenied = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem habitualFacultyExternalGate_blocked (habitualFaculty : Bool) :
    habitualFacultyExternalGate habitualFaculty false = false := by
  cases habitualFaculty <;> decide

/-- p1: Bishop's ordinary worldwide liceity of exercise. -/
def worldwideEpiscopalFacultyUse (bishop : Bool) (particularDenialByDiocesanBishop : Bool) : Bool :=
  (bishop && (!particularDenialByDiocesanBishop))

/-- Sufficient local test: fixing particularDenialByDiocesanBishop = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem worldwideEpiscopalFacultyUse_blocked (bishop : Bool) :
    worldwideEpiscopalFacultyUse bishop true = false := by
  cases bishop <;> decide

/-- p1: Worldwide faculty by law. -/
def papalCardinalConfessionFaculty (pope : Bool) (cardinal : Bool) : Bool :=
  (pope || cardinal)

/-- Sufficient local test: fixing cardinal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem papalCardinalConfessionFaculty_sufficient (pope : Bool) :
    papalCardinalConfessionFaculty pope true = true := by
  cases pope <;> decide

/-- p3: Distinct personal scope and liceity of exercise. -/
def religiousHouseConfessionUseGate (facultyByOfficeOrCompetentSuperior : Bool) (memberOrResident : Bool) (subjectOfDenyingSuperior : Bool) (particularDenial : Bool) : Bool :=
  (facultyByOfficeOrCompetentSuperior && memberOrResident && (!(subjectOfDenyingSuperior && particularDenial)))

/-- Sufficient local test: fixing memberOrResident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousHouseConfessionUseGate_blocked (facultyByOfficeOrCompetentSuperior : Bool) (subjectOfDenyingSuperior : Bool) (particularDenial : Bool) :
    religiousHouseConfessionUseGate facultyByOfficeOrCompetentSuperior false subjectOfDenyingSuperior particularDenial = false := by
  cases facultyByOfficeOrCompetentSuperior <;> cases subjectOfDenyingSuperior <;> cases particularDenial <;> decide

/-- Sufficient local test: fixing facultyByOfficeOrCompetentSuperior = true, memberOrResident = true, particularDenial = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousHouseConfessionUseGate_sufficient (subjectOfDenyingSuperior : Bool) :
    religiousHouseConfessionUseGate true true subjectOfDenyingSuperior false = true := by
  cases subjectOfDenyingSuperior <;> decide

/-- Scope of portable faculty, with 974 §§2–3. -/
def portableHabitualFacultyGate (habitualByOffice : Bool) (habitualByIncardinationOrdinary : Bool) (habitualByDomicileOrdinary : Bool) (localOrdinaryDenial : Bool) (applicableRevocation : Bool) : Bool :=
  ((habitualByOffice || habitualByIncardinationOrdinary || habitualByDomicileOrdinary) && (!localOrdinaryDenial) && (!applicableRevocation))

/-- Sufficient local test: fixing applicableRevocation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem portableHabitualFacultyGate_blocked (habitualByOffice : Bool) (habitualByIncardinationOrdinary : Bool) (habitualByDomicileOrdinary : Bool) (localOrdinaryDenial : Bool) :
    portableHabitualFacultyGate habitualByOffice habitualByIncardinationOrdinary habitualByDomicileOrdinary localOrdinaryDenial true = false := by
  cases habitualByOffice <;> cases habitualByIncardinationOrdinary <;> cases habitualByDomicileOrdinary <;> cases localOrdinaryDenial <;> decide

/-- Sufficient local test: fixing habitualByDomicileOrdinary = true, localOrdinaryDenial = false, applicableRevocation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem portableHabitualFacultyGate_sufficient (habitualByOffice : Bool) (habitualByIncardinationOrdinary : Bool) :
    portableHabitualFacultyGate habitualByOffice habitualByIncardinationOrdinary true false false = true := by
  cases habitualByOffice <;> cases habitualByIncardinationOrdinary <;> decide

end CanonLaw.BookIV.Canon967
