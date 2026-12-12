import Std

namespace CanonLaw.BookIV.Canon968

/- Canon 968: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: office-based faculty within jurisdiction. -/
def pastorOfficeFaculty (pastor : Bool) (withinJurisdiction : Bool) : Bool :=
  (pastor && withinJurisdiction)

/-- Sufficient local test: fixing withinJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorOfficeFaculty_blocked (pastor : Bool) :
    pastorOfficeFaculty pastor false = false := by
  cases pastor <;> decide

/-- p2: Office faculty with specified persons and exception. -/
def religiousSuperiorConfessionFaculty (clericalPontificalInstituteOrSociety : Bool) (executiveGovernance : Bool) (subjectOrResident : Bool) (exception630p4 : Bool) : Bool :=
  (clericalPontificalInstituteOrSociety && executiveGovernance && subjectOrResident && (!exception630p4))

/-- Sufficient local test: fixing exception630p4 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousSuperiorConfessionFaculty_blocked (clericalPontificalInstituteOrSociety : Bool) (executiveGovernance : Bool) (subjectOrResident : Bool) :
    religiousSuperiorConfessionFaculty clericalPontificalInstituteOrSociety executiveGovernance subjectOrResident true = false := by
  cases clericalPontificalInstituteOrSociety <;> cases executiveGovernance <;> cases subjectOrResident <;> decide

/-- All §1 office categories, not only pastor. -/
def officeBasedFacultyGate (localOrdinary : Bool) (canonPenitentiary : Bool) (pastor : Bool) (pastorSubstitute : Bool) (withinJurisdiction : Bool) : Bool :=
  ((localOrdinary || canonPenitentiary || pastor || pastorSubstitute) && withinJurisdiction)

/-- Sufficient local test: fixing withinJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeBasedFacultyGate_blocked (localOrdinary : Bool) (canonPenitentiary : Bool) (pastor : Bool) (pastorSubstitute : Bool) :
    officeBasedFacultyGate localOrdinary canonPenitentiary pastor pastorSubstitute false = false := by
  cases localOrdinary <;> cases canonPenitentiary <;> cases pastor <;> cases pastorSubstitute <;> decide

/-- Sufficient local test: fixing pastorSubstitute = true, withinJurisdiction = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeBasedFacultyGate_sufficient (localOrdinary : Bool) (canonPenitentiary : Bool) (pastor : Bool) :
    officeBasedFacultyGate localOrdinary canonPenitentiary pastor true true = true := by
  cases localOrdinary <;> cases canonPenitentiary <;> cases pastor <;> decide

end CanonLaw.BookIV.Canon968
