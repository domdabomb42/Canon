import CanonLaw.Stage4.ExecutiveSubdelegation
import CanonLaw.Stage4.CollegialVoting

/-! Cc.139–140, local witness in
`data/processed/reconciled-candidate-inventory.json`. Petition, competence,
engagement, notice and the manner of several delegates are separate. -/
namespace CanonLaw.Stage4.ConcurrentExecutiveAuthority

open CanonLaw.Ontology
open CanonLaw.Stage4.Governance

structure ConcurrentAuthorityCase where
  facts : CoherentFacts
  affair : ActId
  petitioner : SubjectId
  petition : ActId
  petitionActor : facts.facts.participant petition petitioner .actor
  petitionFor : ActId → ActId → Prop
  identifiedPetition : petitionFor petition affair
  approached : SubjectId
  petitionSubmittedTo : ActId → SubjectId → Prop
  actualSubmission : petitionSubmittedTo petition approached
  other : SubjectId
  distinctAuthorities : approached ≠ other
  approachedHigherThanOther : Prop
  competentExecutive : SubjectId → ActId → Instant → Prop
  instant : Instant
  approachedCompetent : competentExecutive approached affair instant
  otherCompetent : competentExecutive other affair instant
  selectedSuspensionLaw : Option VersionId
  suspensionSurveyComplete : Prop
  expresslySuspends : VersionId → SubjectId → ActId → Prop
  graveAndUrgentCause : Prop
  lowerEngagement : Option ActId
  engagesAffair : ActId → SubjectId → ActId → Prop
  engagementActual : ∀ act, lowerEngagement = some act →
    engagesAffair act other affair
  higherNoticeAt : Option Instant
  immediatelyFeasibleNoticeAt : Instant
  higherNotified : SubjectId → SubjectId → ActId → Instant → Prop

def SuspensionExceptionByCanon139p1
    (c : ConcurrentAuthorityCase) : Prop :=
  ∃ law, c.selectedSuspensionLaw = some law ∧
    c.expresslySuspends law c.other c.affair

def OtherAuthorityRetainsPowerByCanon139p1
    (c : ConcurrentAuthorityCase) : Prop :=
  c.suspensionSurveyComplete ∧
  ¬ SuspensionExceptionByCanon139p1 c ∧
  c.competentExecutive c.other c.affair c.instant

theorem petition_to_higher_authority_does_not_itself_suspend_other
    (c : ConcurrentAuthorityCase)
    (surveyed : c.suspensionSurveyComplete)
    (noException : ¬ SuspensionExceptionByCanon139p1 c) :
    OtherAuthorityRetainsPowerByCanon139p1 c :=
  ⟨surveyed, noException, c.otherCompetent⟩

theorem explicit_suspension_blocks_default_continuation
    (c : ConcurrentAuthorityCase) (law : VersionId)
    (selected : c.selectedSuspensionLaw = some law)
    (suspends : c.expresslySuspends law c.other c.affair) :
    ¬ OtherAuthorityRetainsPowerByCanon139p1 c := by
  intro retained
  exact retained.2.1 ⟨law, selected, suspends⟩

def LowerMayEngageByCanon139p2 (c : ConcurrentAuthorityCase) : Prop :=
  c.approachedHigherThanOther ∧ c.graveAndUrgentCause

def LowerNoticeDutyMetByCanon139p2 (c : ConcurrentAuthorityCase) : Prop :=
  ∀ act, c.lowerEngagement = some act →
    LowerMayEngageByCanon139p2 c ∧
    c.higherNoticeAt = some c.immediatelyFeasibleNoticeAt ∧
    c.higherNotified c.other c.approached c.affair
      c.immediatelyFeasibleNoticeAt

theorem lower_engagement_without_grave_urgent_cause_violates_canon139
    (c : ConcurrentAuthorityCase) (act : ActId)
    (engaged : c.lowerEngagement = some act)
    (noCause : ¬ c.graveAndUrgentCause) :
    ¬ LowerNoticeDutyMetByCanon139p2 c := by
  intro duty
  exact noCause (duty act engaged).1.2

theorem competent_power_can_persist_while_lower_engagement_is_barred
    (c : ConcurrentAuthorityCase)
    (surveyed : c.suspensionSurveyComplete)
    (noException : ¬ SuspensionExceptionByCanon139p1 c)
    (noCause : ¬ c.graveAndUrgentCause) :
    OtherAuthorityRetainsPowerByCanon139p1 c ∧
      ¬ LowerMayEngageByCanon139p2 c := by
  refine ⟨⟨surveyed, noException, c.otherCompetent⟩, ?_⟩
  intro mayEngage
  exact noCause mayEngage.2

inductive DelegationStyle where | inSolidum | collegial deriving DecidableEq

structure MultipleDelegatesCase where
  facts : CoherentFacts
  affair : ActId
  grant : ActId
  grantor : SubjectId
  jurisdiction : JurisdictionId
  grantedAt : Instant
  grantEvent : EventId
  grantOccurred : facts.facts.eventOccurred grantEvent grantedAt
  grantActor : facts.facts.participant grant grantor .actor
  grantActEvent : ActId → EventId → Prop
  actualGrantEvent : grantActEvent grant grantEvent
  delegates : List SubjectId
  distinctDelegates : delegates.Nodup
  atLeastTwo : 2 ≤ delegates.length
  actuallyDelegated : ∀ delegate, delegate ∈ delegates →
    facts.facts.delegatedBy grantor delegate jurisdiction grantedAt
  explicitlySpecifiedStyle : Option DelegationStyle
  grantTermsSurveyComplete : Prop
  grantExpressesStyle : ActId → DelegationStyle → Prop
  expressionCoherent : ∀ style,
    explicitlySpecifiedStyle = some style →
      grantExpressesStyle grant style
  beganAt : SubjectId → Option Instant
  beginEvent : SubjectId → EventId
  beginAct : SubjectId → ActId
  beginsAffair : ActId → ActId → Prop
  beginCoherent : ∀ delegate time, beganAt delegate = some time →
    facts.facts.eventOccurred (beginEvent delegate) time ∧
    facts.facts.participant (beginAct delegate) delegate .actor ∧
    beginsAffair (beginAct delegate) affair
  impededAfterBeginning : SubjectId → Prop
  unwillingToContinue : SubjectId → Prop
  mandateChangesCollegialRule : Prop
  collegialAffair : CanonLaw.Stage4.CollegialVoting.OtherAffairCase
  collegialMeetingOn : InstitutionId → ActId → Prop
  affairMatchesMeeting : collegialMeetingOn collegialAffair.meeting.college
    affair

def PresumedStyleByCanon140p3 (c : MultipleDelegatesCase) :
    DelegationStyle :=
  c.explicitlySpecifiedStyle.getD .inSolidum

def PresumptionAvailableByCanon140p3 (c : MultipleDelegatesCase) : Prop :=
  c.grantTermsSurveyComplete ∧ c.explicitlySpecifiedStyle = none

theorem silent_grant_presumes_in_solidum
    (c : MultipleDelegatesCase)
    (silent : PresumptionAvailableByCanon140p3 c) :
    PresumedStyleByCanon140p3 c = .inSolidum := by
  simp [PresumedStyleByCanon140p3, silent.2]

theorem explicit_collegial_grant_displaces_in_solidum_presumption
    (c : MultipleDelegatesCase)
    (specified : c.explicitlySpecifiedStyle = some .collegial) :
    PresumedStyleByCanon140p3 c = .collegial := by
  simp [PresumedStyleByCanon140p3, specified]

def FirstDelegateExcludesByCanon140p1
    (c : MultipleDelegatesCase) (first other : SubjectId) : Prop :=
  c.grantTermsSurveyComplete ∧
  PresumedStyleByCanon140p3 c = .inSolidum ∧
  first ∈ c.delegates ∧ other ∈ c.delegates ∧ first ≠ other ∧
  (∃ firstTime,
    c.beganAt first = some firstTime ∧
    ∀ otherTime, c.beganAt other = some otherTime →
      firstTime.tick < otherTime.tick) ∧
  ¬ c.impededAfterBeginning first ∧
  ¬ c.unwillingToContinue first

theorem impeded_first_delegate_does_not_exclude_other
    (c : MultipleDelegatesCase) (first other : SubjectId)
    (impeded : c.impededAfterBeginning first) :
    ¬ FirstDelegateExcludesByCanon140p1 c first other := by
  intro exclusion
  exact exclusion.2.2.2.2.2.2.1 impeded

theorem willing_first_delegate_excludes_later_in_solidum_delegate
    (c : MultipleDelegatesCase) (first other : SubjectId)
    (surveyed : c.grantTermsSurveyComplete)
    (solidum : PresumedStyleByCanon140p3 c = .inSolidum)
    (firstListed : first ∈ c.delegates)
    (otherListed : other ∈ c.delegates)
    (different : first ≠ other)
    (firstTime : Instant)
    (firstBegan : c.beganAt first = some firstTime)
    (earlier : ∀ otherTime, c.beganAt other = some otherTime →
      firstTime.tick < otherTime.tick)
    (notImpeded : ¬ c.impededAfterBeginning first)
    (continues : ¬ c.unwillingToContinue first) :
    FirstDelegateExcludesByCanon140p1 c first other :=
  ⟨surveyed, solidum, firstListed, otherListed, different,
    ⟨firstTime, firstBegan, earlier⟩,
    notImpeded, continues⟩

def CollegialRuleByCanon140p2 (c : MultipleDelegatesCase) : Prop :=
  c.grantTermsSurveyComplete ∧
  PresumedStyleByCanon140p3 c = .collegial ∧
  c.collegialMeetingOn c.collegialAffair.meeting.college c.affair ∧
  (c.mandateChangesCollegialRule ∨
    ∃ outcome : Bool,
      CanonLaw.Stage4.CollegialVoting.DecisionByCanon119n2
        c.collegialAffair outcome)

theorem collegial_delegates_without_mandate_exception_need_canon119_decision
    (c : MultipleDelegatesCase)
    (collegial : CollegialRuleByCanon140p2 c)
    (noOther : ¬ c.mandateChangesCollegialRule) :
    ∃ outcome : Bool,
      CanonLaw.Stage4.CollegialVoting.DecisionByCanon119n2
        c.collegialAffair outcome := by
  rcases collegial.2.2.2 with changed | decision
  · exact False.elim (noOther changed)
  · exact decision

inductive IdentifiedCollegialDecisionByCanon140p2
    (c : MultipleDelegatesCase) (outcome : Bool) : Prop where
  | underCanon119 : c.grantTermsSurveyComplete →
      PresumedStyleByCanon140p3 c = .collegial →
      c.collegialMeetingOn c.collegialAffair.meeting.college c.affair →
      ¬ c.mandateChangesCollegialRule →
      CanonLaw.Stage4.CollegialVoting.DecisionByCanon119n2 c.collegialAffair outcome →
      IdentifiedCollegialDecisionByCanon140p2 c outcome

theorem identified_collegial_outcome_under_unaltered_mandate_uses_canon119
    (c : MultipleDelegatesCase) (outcome : Bool)
    (surveyed : c.grantTermsSurveyComplete)
    (collegial : PresumedStyleByCanon140p3 c = .collegial)
    (meeting : c.collegialMeetingOn c.collegialAffair.meeting.college c.affair)
    (unaltered : ¬ c.mandateChangesCollegialRule)
    (decision : CanonLaw.Stage4.CollegialVoting.DecisionByCanon119n2
      c.collegialAffair outcome) :
    IdentifiedCollegialDecisionByCanon140p2 c outcome :=
  .underCanon119 surveyed collegial meeting unaltered decision

end CanonLaw.Stage4.ConcurrentExecutiveAuthority
