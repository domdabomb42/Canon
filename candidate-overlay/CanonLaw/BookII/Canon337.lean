import Std

namespace CanonLaw.BookII.Canon337

/- Canon 337: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: papal recognition of dispersed action. -/
def dispersedCollegialAct (unitedEpiscopalAction : Bool) (publiclyDeclared : Bool) (freelyAccepted : Bool) : Bool :=
  (unitedEpiscopalAction && (publiclyDeclared || freelyAccepted))

/-- Sufficient local test: fixing unitedEpiscopalAction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dispersedCollegialAct_blocked (publiclyDeclared : Bool) (freelyAccepted : Bool) :
    dispersedCollegialAct false publiclyDeclared freelyAccepted = false := by
  cases publiclyDeclared <;> cases freelyAccepted <;> decide

/-- Sufficient local test: fixing unitedEpiscopalAction = true, freelyAccepted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dispersedCollegialAct_sufficient (publiclyDeclared : Bool) :
    dispersedCollegialAct true publiclyDeclared true = true := by
  cases publiclyDeclared <;> decide

/-- [p1] Solemn exercise; c.338 and c.341 remain applicable. -/
def ecumenicalCouncilExerciseRoute (collegeWithHead : Bool) (ecumenicalCouncil : Bool) : Bool :=
  (collegeWithHead && ecumenicalCouncil)

/-- Sufficient local test: fixing ecumenicalCouncil = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecumenicalCouncilExerciseRoute_blocked (collegeWithHead : Bool) :
    ecumenicalCouncilExerciseRoute collegeWithHead false = false := by
  cases collegeWithHead <;> decide

/-- [p3] Choice of modes of collegial exercise. -/
def collegialModeSelectionCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

end CanonLaw.BookII.Canon337
