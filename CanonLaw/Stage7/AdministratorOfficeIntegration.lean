import CanonLaw.Core.Time
import CanonLaw.Core.Acts
import CanonLaw.BookII.Canon427
import CanonLaw.BookIII.Canon833

/-! Stage 7 Book II/III bridge for one diocesan-administrator case. The model
keeps c.427's election/acceptance power gate distinct from c.833's profession
duty. The time ordering is an explicit case input. These predicates do not
decide the liceity or validity effect of a missed profession. -/
namespace CanonLaw.Stage7.AdministratorOfficeIntegration

open CanonLaw.Ontology

structure AdministratorAssumptionCase where
  person : PhysicalPersonId
  acceptanceEvent : EventId
  professionEvent : Option EventId
  acceptanceAt : Instant
  professionAt : Option Instant
  legitimateElection : Bool
  accepted : Bool
  isDiocesanAdministrator : Bool

def PowerGateByCanon427 (c : AdministratorAssumptionCase) : Bool :=
  CanonLaw.BookII.Canon427.obtainsPower c.legitimateElection c.accepted

def ProfessionDutyByCanon833 (c : AdministratorAssumptionCase) : Bool :=
  CanonLaw.BookIII.Canon833.administratorProfessionDuty c.isDiocesanAdministrator

/-- Evidence of duty discharge in this timeline requires a recorded personal
profession event before the identified assumption instant. The relation is
case data; no date conversion or factual inference is supplied here. -/
def ProfessionDutySatisfiedBeforeAssumption (c : AdministratorAssumptionCase) : Bool :=
  match c.professionEvent, c.professionAt with
  | some _, some t =>
      !ProfessionDutyByCanon833 c || decide (t.tick < c.acceptanceAt.tick)
  | _, _ => !ProfessionDutyByCanon833 c

theorem timely_profession_and_accepted_election_keep_both_predicates
    (c : AdministratorAssumptionCase)
    (duty : ProfessionDutyByCanon833 c = true)
    (elected : c.legitimateElection = true)
    (accepted : c.accepted = true)
    (professionEvent : ∃ (event : EventId) (time : Instant),
      c.professionEvent = some event ∧ c.professionAt = some time ∧
        time.tick < c.acceptanceAt.tick) :
    ProfessionDutyByCanon833 c = true ∧
      PowerGateByCanon427 c = true ∧
      ProfessionDutySatisfiedBeforeAssumption c = true := by
  rcases professionEvent with ⟨event, time, eventEq, timeEq, before⟩
  constructor
  · exact duty
  constructor
  · simp [PowerGateByCanon427, CanonLaw.BookII.Canon427.obtainsPower,
      elected, accepted]
  · simp [ProfessionDutySatisfiedBeforeAssumption, eventEq, timeEq,
      duty, before]

/-- Counterexample: in the local c.427 power predicate, legitimate election
and acceptance pass the power gate while the c.833 duty is present and its
recorded-before-assumption condition is unmet. This does not conclude that
the office assumption is licit or valid. -/
theorem missed_profession_does_not_alter_the_local_power_gate :
    let c : AdministratorAssumptionCase := {
      person := ⟨"administrator-1"⟩
      acceptanceEvent := ⟨"acceptance-1"⟩
      professionEvent := none
      acceptanceAt := ⟨10⟩
      professionAt := none
      legitimateElection := true
      accepted := true
      isDiocesanAdministrator := true
    }
    PowerGateByCanon427 c = true ∧
      ProfessionDutyByCanon833 c = true ∧
      ProfessionDutySatisfiedBeforeAssumption c = false := by
  decide

/-- A profession duty alone supplies neither the legitimate-election nor
acceptance inputs required by c.427's local power predicate. -/
theorem profession_duty_alone_does_not_establish_power
    (c : AdministratorAssumptionCase)
    (duty : ProfessionDutyByCanon833 c = true)
    (notElected : c.legitimateElection = false) :
    ProfessionDutyByCanon833 c = true ∧ PowerGateByCanon427 c = false := by
  constructor
  · exact duty
  · simp [PowerGateByCanon427, CanonLaw.BookII.Canon427.obtainsPower,
      notElected]

end CanonLaw.Stage7.AdministratorOfficeIntegration
