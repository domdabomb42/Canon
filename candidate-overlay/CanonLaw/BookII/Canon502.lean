import Std

namespace CanonLaw.BookII.Canon502

/- Canon 502: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: number of priests at constitution. -/
def consultorCountGate (count : Nat) : Bool :=
  ((decide (count ≥ 6)) && (decide (count ≤ 12)))

/-- §1: functions continue beyond five years. -/
def holdoverFunction (collegeOfConsultors : Bool) (termExpired : Bool) (successorCollegeEstablished : Bool) : Bool :=
  (collegeOfConsultors && termExpired && (!successorCollegeEstablished))

/-- Sufficient local test: fixing successorCollegeEstablished = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem holdoverFunction_blocked (collegeOfConsultors : Bool) (termExpired : Bool) :
    holdoverFunction collegeOfConsultors termExpired true = false := by
  cases collegeOfConsultors <;> cases termExpired <;> decide

/-- [p2] Priority of temporary governor, then senior in ordination. -/
def consultorPresidingFallback (seeVacantOrImpeded : Bool) (temporaryGovernorExists : Bool) (governorPresides : Bool) (seniorPriestOrdination : Bool) : Bool :=
  ((seeVacantOrImpeded && temporaryGovernorExists && governorPresides) || (seeVacantOrImpeded && (!temporaryGovernorExists) && seniorPriestOrdination))

/-- Sufficient local test: fixing seeVacantOrImpeded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consultorPresidingFallback_blocked (temporaryGovernorExists : Bool) (governorPresides : Bool) (seniorPriestOrdination : Bool) :
    consultorPresidingFallback false temporaryGovernorExists governorPresides seniorPriestOrdination = false := by
  cases temporaryGovernorExists <;> cases governorPresides <;> cases seniorPriestOrdination <;> decide

/-- Sufficient local test: fixing seeVacantOrImpeded = true, governorPresides = true, seniorPriestOrdination = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consultorPresidingFallback_sufficient (temporaryGovernorExists : Bool) :
    consultorPresidingFallback true temporaryGovernorExists true true = true := by
  cases temporaryGovernorExists <;> decide

/-- [p3] Optional statutory substitution. -/
def cathedralChapterConsultorSubstitution (conferenceAssignsFunctions : Bool) (cathedralChapter : Bool) : Bool :=
  (conferenceAssignsFunctions && cathedralChapter)

/-- Sufficient local test: fixing cathedralChapter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cathedralChapterConsultorSubstitution_blocked (conferenceAssignsFunctions : Bool) :
    cathedralChapterConsultorSubstitution conferenceAssignsFunctions false = false := by
  cases conferenceAssignsFunctions <;> decide

/-- [p4] Default mission council takes functions. -/
def missionCouncilConsultorSubstitution (apostolicVicariateOrPrefecture : Bool) (missionCouncil : Bool) (lawOtherwise : Bool) : Bool :=
  (apostolicVicariateOrPrefecture && missionCouncil && (!lawOtherwise))

/-- Sufficient local test: fixing lawOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionCouncilConsultorSubstitution_blocked (apostolicVicariateOrPrefecture : Bool) (missionCouncil : Bool) :
    missionCouncilConsultorSubstitution apostolicVicariateOrPrefecture missionCouncil true = false := by
  cases apostolicVicariateOrPrefecture <;> cases missionCouncil <;> decide

end CanonLaw.BookII.Canon502
