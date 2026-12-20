import CanonLaw.Stage4.ExecutiveTerritorialScope
import CanonLaw.Stage4.ExecutivePowerInterpretation
import CanonLaw.Stage4.DelegatedPowerCessation
import CanonLaw.Stage4.SuppliedExecutivePower
import CanonLaw.Stage4.ConcurrentExecutiveAuthority
import CanonLaw.Stage4.OrdinaryPowerContinuity

/-! C.135 §4, local witness in
`data/processed/reconciled-candidate-inventory.json`. This clause refers
executive exercise to the nine following canons. Relevance to a particular
act is supplied by a context, without a Stage 5 applicability engine.
Typed bridges require same-act evidence from each applicable prescript; applicability itself remains a supplied legal assessment. -/
namespace CanonLaw.Stage4.ExecutivePrescriptObservance

open CanonLaw.Ontology
open CanonLaw.Stage4.ExecutiveSubdelegation
open CanonLaw.Stage4.ConcurrentExecutiveAuthority
open CanonLaw.Stage4.Governance
open CanonLaw.Stage4.DelegatedPowerCessation
open CanonLaw.Stage4.OrdinaryPowerContinuity

inductive FollowingCanon where
  | c136 | c137 | c138 | c139 | c140 | c141 | c142 | c143 | c144
  deriving DecidableEq

def FollowingCanon.number : FollowingCanon → Nat
  | .c136 => 136 | .c137 => 137 | .c138 => 138
  | .c139 => 139 | .c140 => 140 | .c141 => 141
  | .c142 => 142 | .c143 => 143 | .c144 => 144

theorem following_executive_canons_are_exactly_136_through_144
    (canon : FollowingCanon) :
    136 ≤ canon.number ∧ canon.number ≤ 144 := by
  cases canon <;> decide

structure ExecutiveObservanceCase where
  facts : CoherentFacts
  act : ActId
  affair : ActId
  actConcernsAffair : ActId → ActId → Prop
  identifiedAffair : actConcernsAffair act affair
  performedAct : Act
  event : Event
  actIdentity : performedAct.id = act
  actEvent : performedAct.event = event.id
  coherentAct : actCoherent facts performedAct
  coherentEvent : eventCoherent facts event
  exerciser : SubjectId
  jurisdiction : JurisdictionId
  reviewedAt : Instant
  reviewAfterExercise : event.occurredAt.tick ≤ reviewedAt.tick
  actor : facts.facts.participant act exerciser .actor
  exercisesExecutivePower : ActId → SubjectId → JurisdictionId → Instant → Prop
  actualExecutiveExercise : exercisesExecutivePower act exerciser jurisdiction event.occurredAt
  applicabilityReviewed : Prop
  applicable : FollowingCanon → ActId → Instant → Prop
  observed : FollowingCanon → ActId → Prop
  territorial : Option CanonLaw.Stage4.ExecutiveTerritorialScope.ExecutiveTerritoryCase
  territoryMatches : ∀ c, territorial = some c →
    c.act = act ∧ c.authority = exerciser ∧ c.instant = event.occurredAt
  territoryRequired : applicable .c136 act event.occurredAt → ∃ c, territorial = some c
  territoryObservedSound : ∀ c, territorial = some c →
    observed .c136 act →
    CanonLaw.Stage4.ExecutiveTerritorialScope.MayExerciseExecutivePowerByCanon136 c
  interpretation : Option CanonLaw.Stage4.ExecutivePowerInterpretation.ExecutiveInterpretationCase
  interpretationMatches : ∀ c, interpretation = some c →
    c.actor = exerciser ∧ c.jurisdiction = jurisdiction ∧ c.time = event.occurredAt
  interpretationRequired : applicable .c138 act event.occurredAt → ∃ c, interpretation = some c
  interpretationObservedSound : ∀ c, interpretation = some c →
    observed .c138 act →
    CanonLaw.Stage4.ExecutivePowerInterpretation.GrantedPowerByCanon138 c act
  delegationObservedSound : observed .c137 act →
    ((∃ grant : OrdinaryExecutiveDelegationCase, grant.proposedGrant = act ∧
      exerciser = .physical grant.grantor ∧ grant.power.jurisdiction = jurisdiction ∧
      grant.instant = event.occurredAt ∧ OrdinaryDelegationRouteByCanon137p1 grant) ∨
     (∃ grant : ExecutiveGrantCase, grant.subdelegationAct = act ∧
      grant.original.delegate = exerciser ∧ grant.original.jurisdiction = jurisdiction ∧
      grant.subdelegationAt = event.occurredAt ∧
      (ApostolicSubdelegationByCanon137p2 grant ∨
        OtherOrdinarySubdelegationByCanon137p3 grant ∨ FurtherSubdelegationByCanon137p4 grant)))
  concurrentObservedSound : observed .c139 act →
    ∃ power : ConcurrentAuthorityCase, power.other = exerciser ∧ power.affair = affair ∧
      power.instant = event.occurredAt ∧ OtherAuthorityRetainsPowerByCanon139p1 power ∧
      (power.approachedHigherThanOther →
        ∃ notice : ConcurrentAuthorityCase, notice.other = exerciser ∧ notice.affair = affair ∧
          notice.approached = power.approached ∧ notice.petition = power.petition ∧
          notice.instant = reviewedAt ∧ ActualLowerEngagementByCanon139p2 notice act event.occurredAt ∧
          LowerEngagementCompliesByCanon139p2 notice ∧ LowerNoticeDutyMetByCanon139p2 notice)
  multipleObservedSound : observed .c140 act →
    ∃ multiple : MultipleDelegatesCase, multiple.affair = affair ∧
      exerciser ∈ multiple.delegates ∧ multiple.jurisdiction = jurisdiction ∧
      multiple.assessmentAt = event.occurredAt ∧ multiple.grantTermsSurveyComplete ∧
      ((ApplicableDelegationStyleByCanon140p3 multiple .inSolidum ∧
        multiple.beginningSurveyComplete ∧
        ∀ other, ¬ FirstDelegateExcludesByCanon140p1 multiple other exerciser) ∨
      (∃ collegial : CollegialDelegatesCase, collegial.multiple = multiple ∧
        CollegialRuleCompliesByCanon140p2 collegial))
  successiveObservedSound : observed .c141 act →
    ∃ c : SuccessiveDelegations, c.affair = affair ∧
      ResponsibleDelegateDutyByCanon141 c event.occurredAt exerciser ∧
      ∃ grant, firstUnrevoked? c.grants event.occurredAt = some grant ∧
        grant.mandate.delegate = exerciser ∧ grant.mandate.jurisdiction = jurisdiction
  cessationSurveyComplete : DelegationCessationCase → Prop
  delegatedContinuanceObservedSound : observed .c142 act →
    ((∃ c : DelegationCessationCase, c.mandate.delegate = exerciser ∧
      c.mandate.jurisdiction = jurisdiction ∧ c.observedAt = event.occurredAt ∧
      cessationSurveyComplete c ∧ ¬ CeasedByCanon142p1 c) ∨
     (∃ c : LateInternalActCase, c.action = act ∧ c.actTime = event.occurredAt ∧
      c.cessation.mandate.delegate = exerciser ∧ c.cessation.mandate.jurisdiction = jurisdiction ∧
      ValidByCanon142p2 c))
  reviewedOrdinaryOfficeLoss : OrdinaryPowerCase → Prop
  actualOrdinaryPowerForExercise : OrdinaryPowerCase → ActId → Prop
  relevantOrdinaryChallenge : OrdinaryPowerChallengeCase → Prop
  ordinaryChallengeSurveyComplete : OrdinaryPowerCase → Prop
  ordinaryContinuanceObservedSound : observed .c143 act →
    ∃ power : OrdinaryPowerCase, exerciser = .physical power.holder ∧
      power.jurisdiction = jurisdiction ∧ power.assessment = event.occurredAt ∧
      actualOrdinaryPowerForExercise power act ∧ reviewedOrdinaryOfficeLoss power ∧ ¬ CeasedByCanon143p1 power ∧
      ordinaryChallengeSurveyComplete power ∧
      (∀ challenge, relevantOrdinaryChallenge challenge → challenge.power = power →
        ¬ DefaultSuspensionByCanon143p2 challenge)
  supply : Option CanonLaw.Stage4.SuppliedExecutivePower.SupplyCase
  supplyForum : CanonLaw.Stage4.SuppliedExecutivePower.Forum
  supplyMatches : ∀ c, supply = some c →
    c.action = act ∧ c.actor = exerciser ∧ c.actionTime = event.occurredAt ∧
    c.jurisdiction = jurisdiction
  supplyRequired : applicable .c144 act event.occurredAt → ∃ c, supply = some c
  supplyObservedSound : ∀ c, supply = some c →
    observed .c144 act →
    CanonLaw.Stage4.SuppliedExecutivePower.ExecutivePowerSuppliedByCanon144p1
      c supplyForum

/-- The command to observe each applicable prescript is independent of
whether the actual exercise complied. Completion of applicability
review is required for the universal compliance assessment. -/
def ObservanceDutyByCanon135p4 (c : ExecutiveObservanceCase) (prescript : FollowingCanon) : Prop :=
  c.applicable prescript c.act c.event.occurredAt

def ObservanceCompliesByCanon135p4 (c : ExecutiveObservanceCase) : Prop :=
  c.applicabilityReviewed ∧
    ∀ prescript, ObservanceDutyByCanon135p4 c prescript → c.observed prescript c.act

theorem unobserved_applicable_following_canon_violates_canon135p4
    (c : ExecutiveObservanceCase) (prescript : FollowingCanon)
    (relevant : ObservanceDutyByCanon135p4 c prescript)
    (notObserved : ¬ c.observed prescript c.act) :
    ¬ ObservanceCompliesByCanon135p4 c :=
  fun compliance => notObserved (compliance.2 prescript relevant)

theorem territorial_observance_requires_canon136_power_route
    (c : ExecutiveObservanceCase)
    (relevant : ObservanceDutyByCanon135p4 c .c136)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    ∃ territory, c.territorial = some territory ∧
      CanonLaw.Stage4.ExecutiveTerritorialScope.MayExerciseExecutivePowerByCanon136 territory := by
  obtain ⟨territory,selected⟩ := c.territoryRequired relevant
  exact ⟨territory,selected,c.territoryObservedSound territory selected (compliance.2 .c136 relevant)⟩

theorem interpretation_observance_requires_granted_power
    (c : ExecutiveObservanceCase)
    (relevant : ObservanceDutyByCanon135p4 c .c138)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    ∃ interpretation, c.interpretation = some interpretation ∧
      CanonLaw.Stage4.ExecutivePowerInterpretation.GrantedPowerByCanon138 interpretation c.act := by
  obtain ⟨interpretation,selected⟩ := c.interpretationRequired relevant
  exact ⟨interpretation,selected,c.interpretationObservedSound interpretation selected (compliance.2 .c138 relevant)⟩

theorem supplied_power_observance_requires_same_forum
    (c : ExecutiveObservanceCase)
    (relevant : ObservanceDutyByCanon135p4 c .c144)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    ∃ supply, c.supply = some supply ∧
      CanonLaw.Stage4.SuppliedExecutivePower.ExecutivePowerSuppliedByCanon144p1 supply c.supplyForum := by
  obtain ⟨supply,selected⟩ := c.supplyRequired relevant
  exact ⟨supply,selected,c.supplyObservedSound supply selected (compliance.2 .c144 relevant)⟩

theorem delegation_observance_requires_canon137_route
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c137)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    (∃ grant : OrdinaryExecutiveDelegationCase, grant.proposedGrant = c.act ∧
      OrdinaryDelegationRouteByCanon137p1 grant) ∨
    (∃ grant : ExecutiveGrantCase, grant.subdelegationAct = c.act ∧
      (ApostolicSubdelegationByCanon137p2 grant ∨
        OtherOrdinarySubdelegationByCanon137p3 grant ∨ FurtherSubdelegationByCanon137p4 grant)) := by
  rcases c.delegationObservedSound (compliance.2 .c137 relevant) with
    ⟨grant,act,_,_,_,route⟩ | ⟨grant,act,_,_,_,route⟩
  · exact Or.inl ⟨grant,act,route⟩
  · exact Or.inr ⟨grant,act,route⟩

theorem concurrent_observance_requires_canon139_retention
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c139)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    ∃ power : ConcurrentAuthorityCase, power.other = c.exerciser ∧
      power.affair = c.affair ∧ OtherAuthorityRetainsPowerByCanon139p1 power := by
  obtain ⟨power,actor,sameAffair,_,retains,_⟩ := c.concurrentObservedSound (compliance.2 .c139 relevant)
  exact ⟨power,actor,sameAffair,retains⟩

theorem multiple_observance_requires_canon140_style
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c140)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    ∃ multiple : MultipleDelegatesCase, multiple.affair = c.affair ∧
      c.exerciser ∈ multiple.delegates ∧
      ((ApplicableDelegationStyleByCanon140p3 multiple .inSolidum ∧
        ∀ other, ¬ FirstDelegateExcludesByCanon140p1 multiple other c.exerciser) ∨
       (∃ collegial : CollegialDelegatesCase, collegial.multiple = multiple ∧
         CollegialRuleCompliesByCanon140p2 collegial)) := by
  obtain ⟨multiple,affair,member,_,_,_,route⟩ := c.multipleObservedSound (compliance.2 .c140 relevant)
  refine ⟨multiple,affair,member,?_⟩
  rcases route with ⟨style,_,notExcluded⟩ | ⟨collegial,same,observed⟩
  · exact Or.inl ⟨style,notExcluded⟩
  · exact Or.inr ⟨collegial,same,observed⟩

theorem successive_observance_requires_canon141_priority
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c141)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    ∃ successive : SuccessiveDelegations, successive.affair = c.affair ∧
      ResponsibleDelegateDutyByCanon141 successive c.event.occurredAt c.exerciser := by
  obtain ⟨successive,affair,duty,_⟩ := c.successiveObservedSound (compliance.2 .c141 relevant)
  exact ⟨successive,affair,duty⟩

theorem delegated_observance_requires_canon142_continuance_or_exception
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c142)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    (∃ cessation : DelegationCessationCase, cessation.mandate.delegate = c.exerciser ∧
      ¬ CeasedByCanon142p1 cessation) ∨
    (∃ late : LateInternalActCase, late.action = c.act ∧ ValidByCanon142p2 late) := by
  rcases c.delegatedContinuanceObservedSound (compliance.2 .c142 relevant) with
    ⟨cessation,actor,_,_,_,notCeased⟩ | ⟨late,act,_,_,_,valid⟩
  · exact Or.inl ⟨cessation,actor,notCeased⟩
  · exact Or.inr ⟨late,act,valid⟩

theorem ordinary_observance_requires_canon143_continuance
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c143)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    ∃ power : OrdinaryPowerCase, c.exerciser = .physical power.holder ∧
      ¬ CeasedByCanon143p1 power ∧
      (∀ challenge, c.relevantOrdinaryChallenge challenge → challenge.power = power →
        ¬ DefaultSuspensionByCanon143p2 challenge) := by
  obtain ⟨power,actor,_,_,_,_,notCeased,_,notSuspended⟩ :=
    c.ordinaryContinuanceObservedSound (compliance.2 .c143 relevant)
  exact ⟨power,actor,notCeased,notSuspended⟩

end CanonLaw.Stage4.ExecutivePrescriptObservance
