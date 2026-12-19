import CanonLaw.Stage4.ElectionBasics

/-! Cc.174 §§1,3 and 175, local witness in
`data/processed/reconciled-candidate-inventory.json`. Commission, consent,
conditions, action and cessation refer to one identified election. -/
namespace CanonLaw.Stage4.ElectionCompromise

open CanonLaw.Ontology
open CanonLaw.Stage4.ElectionBasics

structure ConditionId where key : String deriving DecidableEq, Repr

structure CompromiseCase where
  election : ElectionCase
  commissioners : List PhysicalPersonId
  commissionersDistinct : commissioners.Nodup
  commissionerNonempty : commissioners ≠ []
  suitable : PhysicalPersonId → Prop
  writtenConsentAct : PhysicalPersonId → ActId
  consentActors : ∀ voter, voter ∈ election.electorRoster →
    election.facts.facts.participant (writtenConsentAct voter)
      (.physical voter) .actor
  consentsInWriting : ActId → EventId → Prop
  transfersVoteForThisElection : ActId → PhysicalPersonId → EventId → Prop
  electionByCommissioner : PhysicalPersonId → EventId → Prop
  actsForAllElectors : PhysicalPersonId → InstitutionId → Prop
  statutoryOrLegalException : Prop
  conditionList : List ConditionId
  conditionDistinct : conditionList.Nodup
  contraryToLaw : ConditionId → Bool
  conditionFulfilled : ConditionId → Prop
  followsElectionLaw : PhysicalPersonId → Prop
  firstCommissionerActAt : Option Instant
  revocationAt : Option Instant
  revocationEvent : EventId
  revocationOccurred : ∀ t, revocationAt = some t →
    election.facts.facts.eventOccurred revocationEvent t
  revokedByCollege : EventId → InstitutionId → Prop
  electionCompleted : Prop
  electionNull : Prop

def WrittenUnanimousTransferByCanon174p1 (c : CompromiseCase) : Prop :=
  ∀ voter, voter ∈ c.election.electorRoster →
    c.consentsInWriting (c.writtenConsentAct voter) c.election.event.id ∧
    c.transfersVoteForThisElection (c.writtenConsentAct voter)
      voter c.election.event.id

def AuthorizedCompromiseByCanon174p1 (c : CompromiseCase) : Prop :=
  ¬ c.statutoryOrLegalException ∧
  WrittenUnanimousTransferByCanon174p1 c ∧
  (∀ person, person ∈ c.commissioners →
    c.suitable person ∧
    c.electionByCommissioner person c.election.event.id ∧
    c.actsForAllElectors person c.election.college)

theorem missing_one_electors_written_consent_blocks_compromise
    (c : CompromiseCase) (voter : PhysicalPersonId)
    (member : voter ∈ c.election.electorRoster)
    (unwritten : ¬ c.consentsInWriting
      (c.writtenConsentAct voter) c.election.event.id) :
    ¬ AuthorizedCompromiseByCanon174p1 c := by
  intro authorized
  exact unwritten (authorized.2.1 voter member).1

theorem outsider_commissioner_is_not_excluded_merely_as_outsider
    (c : CompromiseCase) (person : PhysicalPersonId)
    (_outsider : ¬ c.election.member person c.election.college)
    (authorized : AuthorizedCompromiseByCanon174p1 c)
    (commissioned : person ∈ c.commissioners) :
    c.suitable person ∧
      c.actsForAllElectors person c.election.college := by
  exact ⟨(authorized.2.2 person commissioned).1,
    (authorized.2.2 person commissioned).2.2⟩

def EffectiveConditionsByCanon174p3 (c : CompromiseCase)
    (condition : ConditionId) : Prop :=
  condition ∈ c.conditionList ∧ c.contraryToLaw condition = false

def ValidAgainstConditionsByCanon174p3 (c : CompromiseCase) : Prop :=
  (∀ person, person ∈ c.commissioners → c.followsElectionLaw person) ∧
  ∀ condition, EffectiveConditionsByCanon174p3 c condition →
    c.conditionFulfilled condition

theorem condition_contrary_to_law_is_treated_as_unattached
    (c : CompromiseCase) (condition : ConditionId)
    (contrary : c.contraryToLaw condition = true) :
    ¬ EffectiveConditionsByCanon174p3 c condition := by
  intro included
  exact Bool.noConfusion (included.2.symm.trans contrary)

theorem unfulfilled_lawful_condition_blocks_compromise_validity_route
    (c : CompromiseCase) (condition : ConditionId)
    (listed : condition ∈ c.conditionList)
    (lawful : c.contraryToLaw condition = false)
    (unfulfilled : ¬ c.conditionFulfilled condition) :
    ¬ ValidAgainstConditionsByCanon174p3 c := by
  intro valid
  have effective : EffectiveConditionsByCanon174p3 c condition :=
    ⟨listed, lawful⟩
  exact unfulfilled (valid.2 condition effective)

inductive CompromiseCeasedByCanon175 (c : CompromiseCase) : Prop where
  | priorRevocation (revokedAt firstActAt : Instant) :
      c.revocationAt = some revokedAt →
      c.revokedByCollege c.revocationEvent c.election.college →
      (c.firstCommissionerActAt = none ∨
        (c.firstCommissionerActAt = some firstActAt ∧
          revokedAt.tick < firstActAt.tick)) →
      CompromiseCeasedByCanon175 c
  | unmetCondition (condition : ConditionId) :
      EffectiveConditionsByCanon174p3 c condition →
      ¬ c.conditionFulfilled condition →
      CompromiseCeasedByCanon175 c
  | nullCompletedElection :
      c.electionCompleted → c.electionNull →
      CompromiseCeasedByCanon175 c

def VoteRightReturnsByCanon175 (c : CompromiseCase) : Prop :=
  CompromiseCeasedByCanon175 c

theorem prior_group_revocation_returns_electoral_right
    (c : CompromiseCase) (revokedAt firstActAt : Instant)
    (atTime : c.revocationAt = some revokedAt)
    (revoked : c.revokedByCollege c.revocationEvent c.election.college)
    (before : c.firstCommissionerActAt = none ∨
      (c.firstCommissionerActAt = some firstActAt ∧
        revokedAt.tick < firstActAt.tick)) :
    VoteRightReturnsByCanon175 c :=
  .priorRevocation revokedAt firstActAt atTime revoked before

theorem unlawful_condition_cannot_trigger_canon175_unmet_condition_route
    (c : CompromiseCase) (condition : ConditionId)
    (contrary : c.contraryToLaw condition = true) :
    ¬ (EffectiveConditionsByCanon174p3 c condition ∧
      ¬ c.conditionFulfilled condition) := by
  intro h
  exact condition_contrary_to_law_is_treated_as_unattached c condition
    contrary h.1

theorem unmet_lawful_condition_returns_electoral_right
    (c : CompromiseCase) (condition : ConditionId)
    (effective : EffectiveConditionsByCanon174p3 c condition)
    (unmet : ¬ c.conditionFulfilled condition) :
    VoteRightReturnsByCanon175 c :=
  .unmetCondition condition effective unmet

theorem completed_null_election_returns_electoral_right
    (c : CompromiseCase) (completed : c.electionCompleted)
    (null : c.electionNull) : VoteRightReturnsByCanon175 c :=
  .nullCompletedElection completed null

end CanonLaw.Stage4.ElectionCompromise
