import CanonLaw.Stage4.ExecutiveSubdelegation

/-! C.135 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. The three power kinds
are distinct; legislative and judicial delegation have different exceptions. -/
namespace CanonLaw.Stage4.GovernancePowerKinds

open CanonLaw.Ontology
open CanonLaw.Stage4.Governance

theorem governance_power_is_legislative_executive_or_judicial
    (kind : PowerKind) :
    kind = .legislative ∨ kind = .executive ∨ kind = .judicial := by
  cases kind with
  | legislative => exact Or.inl rfl
  | executive => exact Or.inr (Or.inl rfl)
  | judicial => exact Or.inr (Or.inr rfl)

theorem legislative_and_judicial_powers_are_distinct :
    PowerKind.legislative ≠ PowerKind.judicial := by
  decide

inductive LegislativeRank where | supreme | lower deriving DecidableEq

structure LegislativeExerciseCase where
  facts : CoherentFacts
  act : ActId
  performedAct : Act
  event : Event
  actIdentity : performedAct.id = act
  eventLink : performedAct.event = event.id
  coherentAct : actCoherent facts performedAct
  coherentEvent : eventCoherent facts event
  issuer : SubjectId
  actor : facts.facts.participant act issuer .actor
  law : VersionId
  legislativeActFor : ActId → VersionId → Prop
  identifiedLaw : legislativeActFor act law
  rank : LegislativeRank
  actualLegislativeRank : SubjectId → LegislativeRank → Instant → Prop
  rankEstablished : actualLegislativeRank issuer rank event.occurredAt
  applicableMannerSource : VersionId → SubjectId → ActId → Instant → Prop
  mannerPrescribedBy : VersionId → ActId → String → Prop
  mannerSatisfied : ActId → String → Prop
  mannerSurveyComplete : Prop
  higherLawApplies : VersionId → VersionId → Instant → Prop
  contraryToHigherLaw : VersionId → VersionId → Prop

/-- Prescribed exercise manner is a duty and compliance condition. C.135
§2 does not itself declare invalidity for every manner violation. -/
def LegislativeMannerDutyByCanon135p2 (c : LegislativeExerciseCase) (source : VersionId)
    (manner : String) : Prop :=
  c.applicableMannerSource source c.issuer c.act c.event.occurredAt ∧
    c.mannerPrescribedBy source c.act manner

def LegislativeMannerCompliesByCanon135p2 (c : LegislativeExerciseCase) : Prop :=
  c.mannerSurveyComplete ∧
  ∀ source manner, LegislativeMannerDutyByCanon135p2 c source manner →
    c.mannerSatisfied c.act manner

structure LegislativeDelegationCase where
  facts : CoherentFacts
  grant : Act
  event : Event
  eventLink : grant.event = event.id
  coherentAct : actCoherent facts grant
  coherentEvent : eventCoherent facts event
  legislator : SubjectId
  delegate : SubjectId
  jurisdiction : JurisdictionId
  actualGrantor : facts.facts.participant grant.id legislator .actor
  rank : LegislativeRank
  actualLegislativeRank : SubjectId → LegislativeRank → Instant → Prop
  rankEstablished : actualLegislativeRank legislator rank event.occurredAt
  grantOfLegislativePower : ActId → SubjectId → SubjectId → JurisdictionId → Prop
  actualDelegation : grantOfLegislativePower grant.id legislator delegate jurisdiction
  expressLawAllowsDelegation : VersionId → SubjectId → SubjectId → JurisdictionId → ActId → Prop
  applicableLaw : VersionId → ActId → Instant → Prop
  selectedDelegationLaw : Option VersionId
  delegationSurveyComplete : Prop

def ExpressDelegationExceptionByCanon135p2
    (c : LegislativeDelegationCase) : Prop :=
  ∃ law, c.applicableLaw law c.grant.id c.event.occurredAt ∧
    c.expressLawAllowsDelegation law c.legislator c.delegate c.jurisdiction c.grant.id

def InvalidLegislativeDelegationByCanon135p2 (c : LegislativeDelegationCase) : Prop :=
  c.rank = .lower ∧ c.delegationSurveyComplete ∧ ¬ ExpressDelegationExceptionByCanon135p2 c

inductive InvalidLegislativeExerciseByCanon135p2
    (c : LegislativeExerciseCase) : Prop where
  | contraryToHigherLaw (higher : VersionId) :
      c.rank = .lower → c.higherLawApplies higher c.law c.event.occurredAt →
      c.contraryToHigherLaw c.law higher → InvalidLegislativeExerciseByCanon135p2 c

theorem lower_legislator_without_express_law_cannot_delegate_validly
    (c : LegislativeDelegationCase)
    (lower : c.rank = .lower)
    (surveyed : c.delegationSurveyComplete)
    (noExpress : ¬ ExpressDelegationExceptionByCanon135p2 c) :
    InvalidLegislativeDelegationByCanon135p2 c :=
  ⟨lower,surveyed,noExpress⟩

theorem higher_law_conflict_invalidates_lower_legislative_act
    (c : LegislativeExerciseCase) (higher : VersionId)
    (lower : c.rank = .lower)
    (applies : c.higherLawApplies higher c.law c.event.occurredAt)
    (contrary : c.contraryToHigherLaw c.law higher) :
    InvalidLegislativeExerciseByCanon135p2 c :=
  .contraryToHigherLaw higher lower applies contrary

theorem supreme_legislator_avoids_lower_rank_routes
    (c : LegislativeExerciseCase) (supreme : c.rank = .supreme) :
    ¬ InvalidLegislativeExerciseByCanon135p2 c := by
  intro invalid
  cases invalid with
  | contraryToHigherLaw _ lower _ _ => rw [supreme] at lower; cases lower

inductive JudicialPowerHolder where
  | judge (subject : SubjectId)
  | judicialCollege (college : InstitutionId)
  deriving DecidableEq

structure JudicialExerciseCase where
  facts : CoherentFacts
  act : Act
  event : Event
  actEvent : act.event = event.id
  coherentAct : actCoherent facts act
  coherentEvent : eventCoherent facts event
  issuer : SubjectId
  actor : facts.facts.participant act.id issuer .actor
  judicialHolder : JudicialPowerHolder
  holdsJudicialPower : JudicialPowerHolder → Instant → Prop
  holderEstablished : holdsJudicialPower judicialHolder event.occurredAt
  actsForJudicialHolder : SubjectId → JudicialPowerHolder → ActId → Prop
  actualJudicialExercise : actsForJudicialHolder issuer judicialHolder act.id
  applicableMannerLaw : VersionId → JudicialPowerHolder → ActId → Instant → Prop
  mannerPrescribedBy : VersionId → ActId → String → Prop
  mannerSatisfied : ActId → String → Prop
  mannerSurveyComplete : Prop

def JudicialMannerDutyByCanon135p3 (c : JudicialExerciseCase)
    (law : VersionId) (manner : String) : Prop :=
  c.applicableMannerLaw law c.judicialHolder c.act.id c.event.occurredAt ∧
  c.mannerPrescribedBy law c.act.id manner

def JudicialMannerCompliesByCanon135p3 (c : JudicialExerciseCase) : Prop :=
  c.mannerSurveyComplete ∧
    ∀ law manner, JudicialMannerDutyByCanon135p3 c law manner → c.mannerSatisfied c.act.id manner

inductive JudicialDecisionKind where | decree | sentence deriving DecidableEq

/-- Prospective grant scope, independent of the grant being made or
the eventual judicial decision having already been delivered. -/
structure JudicialDelegationCase where
  grant : ActId
  holder : JudicialPowerHolder
  recipient : SubjectId
  decision : ActId
  decisionKind : JudicialDecisionKind
  assessment : Instant
  holdsJudicialPower : JudicialPowerHolder → Instant → Prop
  actualHolder : holdsJudicialPower holder assessment
  decisionWithinJurisdiction : JudicialPowerHolder → ActId → JudicialDecisionKind → Prop
  appliesToDecision : decisionWithinJurisdiction holder decision decisionKind
  delegationScope : ActId → SubjectId → ActId → Prop
  preparesDecision : ActId → ActId → JudicialDecisionKind → Prop
  scopeSurveyComplete : Prop

def NonpreparatoryJudicialDelegationByCanon135p3 (c : JudicialDelegationCase) : Prop :=
  ∃ act, c.delegationScope c.grant c.recipient act ∧
    ¬ c.preparesDecision act c.decision c.decisionKind

def WithinPreparatoryDelegationLimitByCanon135p3 (c : JudicialDelegationCase) : Prop :=
  c.scopeSurveyComplete ∧
    (∃ act, c.delegationScope c.grant c.recipient act) ∧
    ∀ act, c.delegationScope c.grant c.recipient act →
      c.preparesDecision act c.decision c.decisionKind

theorem nonpreparatory_judicial_delegation_is_excluded
    (c : JudicialDelegationCase) (act : ActId)
    (delegated : c.delegationScope c.grant c.recipient act)
    (notPreparatory : ¬ c.preparesDecision act c.decision c.decisionKind) :
    NonpreparatoryJudicialDelegationByCanon135p3 c :=
  ⟨act,delegated,notPreparatory⟩

theorem preparatory_delegation_avoids_this_judicial_bar
    (c : JudicialDelegationCase)
    (preparatory : WithinPreparatoryDelegationLimitByCanon135p3 c) :
    ¬ NonpreparatoryJudicialDelegationByCanon135p3 c := by
  rintro ⟨act,delegated,notPreparatory⟩
  exact notPreparatory (preparatory.2.2 act delegated)

end CanonLaw.Stage4.GovernancePowerKinds
