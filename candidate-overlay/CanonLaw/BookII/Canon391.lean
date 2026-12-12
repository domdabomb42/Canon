import Std

namespace CanonLaw.BookII.Canon391

/- Canon 391: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: personal exercise distinct from executive and judicial channels. -/
def personalLegislativeExercise (diocesanBishop : Bool) (legislativeAct : Bool) (personallyExercises : Bool) : Bool :=
  (diocesanBishop && legislativeAct && personallyExercises)

/-- Sufficient local test: fixing personallyExercises = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem personalLegislativeExercise_blocked (diocesanBishop : Bool) (legislativeAct : Bool) :
    personalLegislativeExercise diocesanBishop legislativeAct false = false := by
  cases diocesanBishop <;> cases legislativeAct <;> decide

/-- [p2] Executive exercise personally or through vicars; legislative personal exercise separate. -/
def executiveExerciseRoute (diocesanBishop : Bool) (personallyOrVicar : Bool) : Bool :=
  (diocesanBishop && personallyOrVicar)

/-- Sufficient local test: fixing personallyOrVicar = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executiveExerciseRoute_blocked (diocesanBishop : Bool) :
    executiveExerciseRoute diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p2] Judicial exercise via judicial personnel under procedural law. -/
def judicialExerciseRoute (diocesanBishop : Bool) (personallyOrJudicialVicarAndJudges : Bool) : Bool :=
  (diocesanBishop && personallyOrJudicialVicarAndJudges)

/-- Sufficient local test: fixing personallyOrJudicialVicarAndJudges = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialExerciseRoute_blocked (diocesanBishop : Bool) :
    judicialExerciseRoute diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p1] Legislative, executive and judicial power under law. -/
def diocesanThreefoldGovernance (diocesanBishop : Bool) (entrustedParticularChurch : Bool) : Bool :=
  (diocesanBishop && entrustedParticularChurch)

/-- Sufficient local test: fixing entrustedParticularChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanThreefoldGovernance_blocked (diocesanBishop : Bool) :
    diocesanThreefoldGovernance diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon391
