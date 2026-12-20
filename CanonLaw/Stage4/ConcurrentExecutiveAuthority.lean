import CanonLaw.Stage4.ExecutiveSubdelegation
import CanonLaw.Stage4.CollegialVoting

/-! Cc.139–140, local witness in
`data/processed/reconciled-candidate-inventory.json`. Petition, competence,
engagement, notice and the manner of several delegates are separate. -/
namespace CanonLaw.Stage4.ConcurrentExecutiveAuthority

open CanonLaw.Ontology
open CanonLaw.Stage4.Governance

inductive ConcurrentPowerOrigin where
  | ordinary | delegated
  deriving DecidableEq

structure ConcurrentAuthorityCase where
  facts : CoherentFacts
  affair : ActId
  petitioner : SubjectId
  petition : ActId
  petitionAct : Act
  petitionEvent : Event
  petitionIdentity : petitionAct.id = petition
  petitionEventLink : petitionAct.event = petitionEvent.id
  coherentPetition : actCoherent facts petitionAct
  coherentPetitionEvent : eventCoherent facts petitionEvent
  petitionActor : facts.facts.participant petition petitioner .actor
  petitionFor : ActId → ActId → Prop
  identifiedPetition : petitionFor petition affair
  approached : SubjectId
  petitionSubmittedTo : ActId → SubjectId → Prop
  actualSubmission : petitionSubmittedTo petition approached
  other : SubjectId
  distinctAuthorities : approached ≠ other
  authorityHigherThan : SubjectId → SubjectId → ActId → Instant → Prop
  competentExecutive : SubjectId → ActId → Instant → Prop
  instant : Instant
  petitionBeforeAssessment : petitionEvent.occurredAt.tick ≤ instant.tick
  approachedCompetent : competentExecutive approached affair petitionEvent.occurredAt
  otherOrigin : ConcurrentPowerOrigin
  powerOtherwiseCompetent : SubjectId → ActId → ConcurrentPowerOrigin → Instant → Prop
  otherCompetent : powerOtherwiseCompetent other affair otherOrigin instant
  selectedSuspensionLaw : Option VersionId
  suspensionSurveyComplete : Prop
  lawAppliesToSuspension : VersionId → ActId → SubjectId → SubjectId → Instant → Prop
  lawDeterminesSuspension : VersionId → ActId → SubjectId → SubjectId → ActId → Prop
  causeForEngagement : WitnessId → SubjectId → SubjectId → ActId → Instant → Prop
  graveCause : WitnessId → ActId → Instant → Prop
  urgentCause : WitnessId → ActId → Instant → Prop
  lowerEngagement : Option ActId
  engagementEvent : ActId → EventId → Prop
  engagesAffair : ActId → SubjectId → ActId → Prop
  noticeFeasibleAt : ActId → Instant → Prop
  higherNotified : EventId → SubjectId → SubjectId → ActId → ActId → Instant → Prop

def ConcurrentAuthorityCase.approachedHigherThanOther (c : ConcurrentAuthorityCase) : Prop :=
  c.authorityHigherThan c.approached c.other c.affair c.instant

def SuspensionExceptionByCanon139p1 (c : ConcurrentAuthorityCase) : Prop :=
  ∃ law, c.lawAppliesToSuspension law c.affair c.approached c.other c.instant ∧
    c.lawDeterminesSuspension law c.petition c.approached c.other c.affair

/-- The approach itself does not suspend an otherwise existing
competence. Other independent grounds of cessation remain distinct. -/
def OtherAuthorityRetainsPowerByCanon139p1
    (c : ConcurrentAuthorityCase) : Prop :=
  c.suspensionSurveyComplete ∧
  ¬ SuspensionExceptionByCanon139p1 c ∧
  c.powerOtherwiseCompetent c.other c.affair c.otherOrigin c.instant

theorem petition_to_higher_authority_does_not_itself_suspend_other
    (c : ConcurrentAuthorityCase)
    (surveyed : c.suspensionSurveyComplete)
    (noException : ¬ SuspensionExceptionByCanon139p1 c) :
    OtherAuthorityRetainsPowerByCanon139p1 c :=
  ⟨surveyed, noException, c.otherCompetent⟩

theorem explicit_suspension_blocks_default_continuation
    (c : ConcurrentAuthorityCase) (law : VersionId)
    (applies : c.lawAppliesToSuspension law c.affair c.approached c.other c.instant)
    (suspends : c.lawDeterminesSuspension law c.petition c.approached c.other c.affair) :
    ¬ OtherAuthorityRetainsPowerByCanon139p1 c := by
  intro retained
  exact retained.2.1 ⟨law, applies, suspends⟩

def GraveAndUrgentCauseByCanon139p2 (c : ConcurrentAuthorityCase) (time : Instant) : Prop :=
  ∃ cause, c.causeForEngagement cause c.other c.approached c.affair time ∧
    c.graveCause cause c.affair time ∧ c.urgentCause cause c.affair time

def LowerMayEngageByCanon139p2 (c : ConcurrentAuthorityCase) : Prop :=
  c.approachedHigherThanOther ∧ GraveAndUrgentCauseByCanon139p2 c c.instant ∧
  OtherAuthorityRetainsPowerByCanon139p1 c

def ActualLowerEngagementByCanon139p2 (c : ConcurrentAuthorityCase) (act : ActId) (time : Instant) : Prop :=
  c.authorityHigherThan c.approached c.other c.affair time ∧
  c.engagesAffair act c.other c.affair ∧ c.facts.facts.participant act c.other .actor ∧
  (∃ event, c.engagementEvent act event ∧ c.facts.facts.eventOccurred event time) ∧
  c.petitionEvent.occurredAt.tick ≤ time.tick ∧ time.tick ≤ c.instant.tick

def LowerEngagementCompliesByCanon139p2 (c : ConcurrentAuthorityCase) : Prop :=
  ∀ act time, ActualLowerEngagementByCanon139p2 c act time →
    GraveAndUrgentCauseByCanon139p2 c time

def LowerNoticeDutyByCanon139p2 (c : ConcurrentAuthorityCase) (act : ActId) (time : Instant) : Prop :=
  ActualLowerEngagementByCanon139p2 c act time ∧ GraveAndUrgentCauseByCanon139p2 c time

def LowerNoticeDutyMetByCanon139p2 (c : ConcurrentAuthorityCase) : Prop :=
  ∀ act time, LowerNoticeDutyByCanon139p2 c act time →
    ∃ notice when, c.facts.facts.eventOccurred notice when ∧
      c.noticeFeasibleAt act when ∧ time.tick ≤ when.tick ∧
      (∀ earlier, time.tick ≤ earlier.tick → earlier.tick < when.tick → ¬ c.noticeFeasibleAt act earlier) ∧
      when.tick ≤ c.instant.tick ∧ c.higherNotified notice c.other c.approached c.affair act when

theorem lower_engagement_without_grave_urgent_cause_violates_canon139
    (c : ConcurrentAuthorityCase) (act : ActId) (time : Instant)
    (engaged : ActualLowerEngagementByCanon139p2 c act time)
    (noCause : ¬ GraveAndUrgentCauseByCanon139p2 c time) :
    ¬ LowerEngagementCompliesByCanon139p2 c :=
  fun compliance => noCause (compliance act time engaged)

theorem competent_power_can_persist_while_lower_engagement_is_barred
    (c : ConcurrentAuthorityCase)
    (surveyed : c.suspensionSurveyComplete)
    (noException : ¬ SuspensionExceptionByCanon139p1 c)
    (noCause : ¬ GraveAndUrgentCauseByCanon139p2 c c.instant) :
    OtherAuthorityRetainsPowerByCanon139p1 c ∧
      ¬ LowerMayEngageByCanon139p2 c :=
  ⟨⟨surveyed,noException,c.otherCompetent⟩,fun mayEngage => noCause mayEngage.2.1⟩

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
  grantsExecutivePower : ActId → JurisdictionId → Prop
  actualExecutiveGrant : grantsExecutivePower grant jurisdiction
  grantActEvent : ActId → EventId → Prop
  actualGrantEvent : grantActEvent grant grantEvent
  delegates : List SubjectId
  distinctDelegates : delegates.Nodup
  atLeastTwo : 2 ≤ delegates.length
  grantDelegatesSameAffair : ActId → SubjectId → ActId → JurisdictionId → Prop
  delegateRosterComplete : ∀ delegate, delegate ∈ delegates ↔ grantDelegatesSameAffair grant delegate affair jurisdiction
  actuallyDelegated : ∀ delegate, delegate ∈ delegates →
    facts.facts.delegatedBy grantor delegate jurisdiction grantedAt
  assessmentAt : Instant
  assessedAfterGrant : grantedAt.tick ≤ assessmentAt.tick
  explicitlySpecifiedStyle : Option DelegationStyle
  grantTermsSurveyComplete : Prop
  grantExpressesStyle : ActId → DelegationStyle → Prop
  expressionCoherent : ∀ style,
    explicitlySpecifiedStyle = some style ↔
      grantExpressesStyle grant style
  establishedGrantStyle : ActId → DelegationStyle → Prop
  explicitEstablishesStyle : ∀ style, grantExpressesStyle grant style →
    establishedGrantStyle grant style
  establishedStyleUnique : ∀ a b, establishedGrantStyle grant a → establishedGrantStyle grant b → a = b
  beginningSurveyComplete : Prop
  beganAt : SubjectId → Option Instant
  firstBeginningOfAffair : ActId → ActId → SubjectId → Prop
  beginActEvent : ActId → EventId → Prop
  beginCoherent : ∀ delegate time, beganAt delegate = some time ↔
    ∃ event act, facts.facts.eventOccurred event time ∧
      facts.facts.participant act delegate .actor ∧ beginActEvent act event ∧
      firstBeginningOfAffair act affair delegate ∧
      grantedAt.tick ≤ time.tick ∧ time.tick ≤ assessmentAt.tick
  impededAfterBeginning : SubjectId → Instant → Instant → Prop
  unwillingToContinue : SubjectId → Instant → Instant → Prop
/-- A rebuttable presumption is an evidence disposition, not a
total default value merely because a summary field is absent. -/
def PresumptionAvailableByCanon140p3 (c : MultipleDelegatesCase) : Prop :=
  c.grantTermsSurveyComplete ∧ ¬ c.establishedGrantStyle c.grant .collegial

def PresumedStyleByCanon140p3 (c : MultipleDelegatesCase) : Prop :=
  PresumptionAvailableByCanon140p3 c

def ApplicableDelegationStyleByCanon140p3 (c : MultipleDelegatesCase)
    (style : DelegationStyle) : Prop :=
  c.establishedGrantStyle c.grant style ∨
    (style = .inSolidum ∧ PresumedStyleByCanon140p3 c)

theorem silent_grant_presumes_in_solidum
    (c : MultipleDelegatesCase)
    (silent : PresumptionAvailableByCanon140p3 c) :
    ApplicableDelegationStyleByCanon140p3 c .inSolidum :=
  Or.inr ⟨rfl,silent⟩

theorem explicit_collegial_grant_displaces_in_solidum_presumption
    (c : MultipleDelegatesCase)
    (specified : c.explicitlySpecifiedStyle = some .collegial) :
    ApplicableDelegationStyleByCanon140p3 c .collegial ∧ ¬ PresumedStyleByCanon140p3 c := by
  have actual := c.explicitEstablishesStyle .collegial ((c.expressionCoherent .collegial).mp specified)
  exact ⟨Or.inl actual,fun presumed => presumed.2 actual⟩

def FirstDelegateInSolidumByCanon140p1
    (c : MultipleDelegatesCase) (first : SubjectId) (firstTime : Instant) : Prop :=
  c.grantTermsSurveyComplete ∧ ApplicableDelegationStyleByCanon140p3 c .inSolidum ∧
  c.beginningSurveyComplete ∧ first ∈ c.delegates ∧
  c.beganAt first = some firstTime ∧
  ∀ p, p ∈ c.delegates → p ≠ first → ∀ otherTime,
    c.beganAt p = some otherTime → firstTime.tick < otherTime.tick

def FirstDelegateExcludesByCanon140p1
    (c : MultipleDelegatesCase) (first other : SubjectId) : Prop :=
  other ∈ c.delegates ∧ first ≠ other ∧
  ∃ firstTime, FirstDelegateInSolidumByCanon140p1 c first firstTime ∧
    ¬ c.impededAfterBeginning first firstTime c.assessmentAt ∧
    ¬ c.unwillingToContinue first firstTime c.assessmentAt

theorem impeded_first_delegate_does_not_exclude_other
    (c : MultipleDelegatesCase) (first other : SubjectId)
    (impeded : ∀ time, c.beganAt first = some time →
      c.impededAfterBeginning first time c.assessmentAt) :
    ¬ FirstDelegateExcludesByCanon140p1 c first other := by
  intro exclusion
  obtain ⟨_,_,time,started,noImpediment,_⟩ := exclusion
  exact noImpediment (impeded time started.2.2.2.2.1)

theorem willing_first_delegate_excludes_later_in_solidum_delegate
    (c : MultipleDelegatesCase) (first other : SubjectId)
    (firstTime : Instant)
    (earliest : FirstDelegateInSolidumByCanon140p1 c first firstTime)
    (otherListed : other ∈ c.delegates) (different : first ≠ other)
    (notImpeded : ¬ c.impededAfterBeginning first firstTime c.assessmentAt)
    (continues : ¬ c.unwillingToContinue first firstTime c.assessmentAt) :
    FirstDelegateExcludesByCanon140p1 c first other :=
  ⟨otherListed,different,firstTime,earliest,notImpeded,continues⟩

open CanonLaw.Stage4.CollegialVoting
open CanonLaw.Stage4.CollegialAndJuridicActs

inductive CollegialMatterKind where | election | otherAffair | allMembersIndividuallyAffected
  deriving DecidableEq

structure CollegialDelegatesCase where
  multiple : MultipleDelegatesCase
  matterKind : CollegialMatterKind
  matterKindEstablished : ActId → CollegialMatterKind → Prop
  actualMatterKind : matterKindEstablished multiple.affair matterKind
  delegateRepresentedBy : SubjectId → PhysicalPersonId → Prop
  representedUniquely : ∀ d p q, delegateRepresentedBy d p → delegateRepresentedBy d q → p = q
  representativeDistinct : ∀ d e p, delegateRepresentedBy d p → delegateRepresentedBy e p → d = e
  validMandateAlternative : WitnessId → ActId → ActId → Prop
  alternativeObserved : WitnessId → ActId → Prop
  alternativePrecedenceResolved : WitnessId → ActId → Prop
  election : Option ElectionCase
  electedCandidate : PhysicalPersonId
  otherAffair : Option OtherAffairCase
  individualApproval : Option IndividuallyAffectedAct
  identifiedCollegeMeeting : InstitutionId → ActId → ActId → Prop

def MandateChangesCollegialRuleByCanon140p2 (c : CollegialDelegatesCase) : Prop :=
  ∃ witness, c.validMandateAlternative witness c.multiple.grant c.multiple.affair

def CollegialRuleByCanon140p2 (c : CollegialDelegatesCase) : Prop :=
  c.multiple.grantTermsSurveyComplete ∧ ApplicableDelegationStyleByCanon140p3 c.multiple .collegial ∧
    ¬ MandateChangesCollegialRuleByCanon140p2 c

def MeetingRepresentsAllDelegatesByCanon140p2 (c : CollegialDelegatesCase) (m : CollegialMeeting) : Prop :=
  c.identifiedCollegeMeeting m.college m.collegialAct c.multiple.affair ∧
  (∀ d, d ∈ c.multiple.delegates → ∃ p, p ∈ m.membersToConvoke ∧ c.delegateRepresentedBy d p) ∧
  ∀ p, p ∈ m.membersToConvoke → ∃ d, d ∈ c.multiple.delegates ∧ c.delegateRepresentedBy d p

def Canon119ProcedureCompliesByCanon140p2 (c : CollegialDelegatesCase) : Prop :=
  match c.matterKind with
  | .election => ∃ election, c.election = some election ∧
      MeetingRepresentsAllDelegatesByCanon140p2 c election.meeting ∧
      ElectedByCanon119n1 election c.electedCandidate
  | .otherAffair => ∃ affair, c.otherAffair = some affair ∧
      MeetingRepresentsAllDelegatesByCanon140p2 c affair.meeting ∧
      ∃ outcome, DecisionByCanon119n2 affair outcome
  | .allMembersIndividuallyAffected => ∃ approval, c.individualApproval = some approval ∧
      approval.act = c.multiple.affair ∧
      (∀ d, approval.member d ↔ d ∈ c.multiple.delegates) ∧
      Canon119IndividualApproval approval

def CollegialMandateAlternativeCompliesByCanon140p2 (c : CollegialDelegatesCase) : Prop :=
  ∃ witness, c.validMandateAlternative witness c.multiple.grant c.multiple.affair ∧
    c.alternativePrecedenceResolved witness c.multiple.affair ∧
    c.alternativeObserved witness c.multiple.affair

def CollegialRuleCompliesByCanon140p2 (c : CollegialDelegatesCase) : Prop :=
  c.multiple.grantTermsSurveyComplete ∧ ApplicableDelegationStyleByCanon140p3 c.multiple .collegial ∧
  ((CollegialRuleByCanon140p2 c ∧ Canon119ProcedureCompliesByCanon140p2 c) ∨
    CollegialMandateAlternativeCompliesByCanon140p2 c)

theorem collegial_delegates_without_mandate_exception_need_canon119_decision
    (c : CollegialDelegatesCase)
    (collegial : CollegialRuleCompliesByCanon140p2 c)
    (noOther : ¬ MandateChangesCollegialRuleByCanon140p2 c) :
    Canon119ProcedureCompliesByCanon140p2 c := by
  rcases collegial.2.2 with ⟨_,decision⟩ | ⟨w,applicable,_,_⟩
  · exact decision
  · exact False.elim (noOther ⟨w,applicable⟩)

inductive IdentifiedCollegialDecisionByCanon140p2
    (c : CollegialDelegatesCase) (outcome : Bool) : Prop where
  | underCanon119 (affair : OtherAffairCase) :
      CollegialRuleByCanon140p2 c →
      c.matterKind = .otherAffair →
      c.otherAffair = some affair →
      MeetingRepresentsAllDelegatesByCanon140p2 c affair.meeting →
      DecisionByCanon119n2 affair outcome →
      IdentifiedCollegialDecisionByCanon140p2 c outcome

theorem identified_collegial_outcome_under_unaltered_mandate_uses_canon119
    (c : CollegialDelegatesCase) (outcome : Bool)
    (affair : OtherAffairCase)
    (duty : CollegialRuleByCanon140p2 c)
    (kind : c.matterKind = .otherAffair)
    (chosen : c.otherAffair = some affair)
    (meeting : MeetingRepresentsAllDelegatesByCanon140p2 c affair.meeting)
    (decision : DecisionByCanon119n2 affair outcome) :
    IdentifiedCollegialDecisionByCanon140p2 c outcome :=
  .underCanon119 affair duty kind chosen meeting decision

end CanonLaw.Stage4.ConcurrentExecutiveAuthority
