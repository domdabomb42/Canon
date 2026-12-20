import CanonLaw.Stage4.Governance
import CanonLaw.Sources.Identity

/-! Cc.130–133, local witness in
`data/processed/reconciled-candidate-inventory.json`. Power origin, forum,
evidence of delegation, faculty succession and mandate manner are distinct. -/
namespace CanonLaw.Stage4.GovernancePowerRules

open CanonLaw.Ontology
open CanonLaw.Stage4.Governance

structure ForumExerciseCase where
  facts : CoherentFacts
  act : Act
  event : Event
  coherentAct : actCoherent facts act
  coherentEvent : eventCoherent facts event
  actEvent : act.event = event.id
  exerciser : SubjectId
  jurisdiction : JurisdictionId
  actor : facts.facts.participant act.id exerciser .actor
  exercisesGovernance : ActId → SubjectId → JurisdictionId → Forum → Prop
  exerciseForum : Forum
  actualExercise : exercisesGovernance act.id exerciser jurisdiction exerciseForum
  externalEffect : String
  naturallyExternalEffect : ActId → JurisdictionId → String → Prop
  lawAppliesToCase : VersionId → ActId → JurisdictionId → Instant → Prop
  lawRecognizesExternally : VersionId → ActId → JurisdictionId → String → Prop
  selectedException : Option VersionId
  surveyComplete : Prop

def SpecificExternalRecognitionByCanon130 (c : ForumExerciseCase) : Prop :=
  ∃ law, c.lawAppliesToCase law c.act.id c.jurisdiction c.event.occurredAt ∧
    c.lawRecognizesExternally law c.act.id c.jurisdiction c.externalEffect

/-- Local forum recognition route only. The effect must be one the same
actual exercise is apt to have; different validity and applicability
conditions remain separately assessed. An internal-only act has no
external recognition of a particular effect absent applicable law. -/
def ExternallyRecognizedByCanon130 (c : ForumExerciseCase) : Prop :=
  c.naturallyExternalEffect c.act.id c.jurisdiction c.externalEffect ∧
    (c.exerciseForum = .external ∨
      (c.exerciseForum = .internal ∧ SpecificExternalRecognitionByCanon130 c))

def ExternalRecognitionExcludedByCanon130 (c : ForumExerciseCase) : Prop :=
  c.exerciseForum = .internal ∧
    c.naturallyExternalEffect c.act.id c.jurisdiction c.externalEffect ∧
    c.surveyComplete ∧ ¬ SpecificExternalRecognitionByCanon130 c

theorem internal_only_exercise_without_specific_law_not_recognized_externally
    (c : ForumExerciseCase)
    (excluded : ExternalRecognitionExcludedByCanon130 c) :
    ¬ ExternallyRecognizedByCanon130 c := by
  intro recognized
  rcases recognized.2 with external | ⟨_, exception⟩
  · rw [excluded.1] at external
    cases external
  · exact excluded.2.2.2 exception

theorem explicit_law_can_recognize_internal_exercise_externally
    (c : ForumExerciseCase) (law : VersionId)
    (internal : c.exerciseForum = .internal)
    (effect : c.naturallyExternalEffect c.act.id c.jurisdiction c.externalEffect)
    (applies : c.lawAppliesToCase law c.act.id c.jurisdiction c.event.occurredAt)
    (recognizes : c.lawRecognizesExternally law c.act.id c.jurisdiction c.externalEffect) :
    ExternallyRecognizedByCanon130 c :=
  ⟨effect,Or.inr ⟨internal,law,applies,recognizes⟩⟩

inductive OrdinaryMode where | proper | vicarious deriving DecidableEq

/-- Classification of ordinary power attaches to the office by law.
An incumbent may separately hold the power; a vacant office is not
thereby converted into delegated power. -/
structure PowerOriginCase where
  facts : CoherentFacts
  holder : PhysicalPersonId
  officePower : OrdinaryOfficePower
  instant : Instant
  applicableLawAt : VersionId → Instant → Prop
  attachesPowerToOffice : VersionId → OfficeId → JurisdictionId → PowerKind → Prop
  attachmentCoherent : officePower.attachedByLaw ↔ ∃ law, applicableLawAt law instant ∧
    attachesPowerToOffice law officePower.office officePower.jurisdiction officePower.powerKind
  ordinaryMode : OrdinaryMode
  modeEstablishedByLaw : VersionId → OfficeId → JurisdictionId → PowerKind → OrdinaryMode → Prop

def OrdinaryByCanon131p1 (c : PowerOriginCase) : Prop :=
  ∃ law, c.applicableLawAt law c.instant ∧
    c.attachesPowerToOffice law c.officePower.office c.officePower.jurisdiction c.officePower.powerKind

def HoldsOrdinaryPowerByCanon131p1 (c : PowerOriginCase) : Prop :=
  OrdinaryByCanon131p1 c ∧ ordinaryGround c.facts c.holder c.officePower c.instant

structure DelegatedOriginCase where
  facts : CoherentFacts
  mandate : Mandate
  grantedAt : Instant
  grantEvent : Event
  grantOccurred : eventCoherent facts grantEvent
  grantTime : grantEvent.occurredAt = grantedAt
  conferredDirectlyToPerson : EventId → SubjectId → SubjectId → JurisdictionId → Prop
  grantNotThroughOffice : EventId → SubjectId → JurisdictionId → Prop


def DelegatedByCanon131p1 (c : DelegatedOriginCase) : Prop :=
  c.conferredDirectlyToPerson c.grantEvent.id c.mandate.grantor c.mandate.delegate c.mandate.jurisdiction ∧
  c.grantNotThroughOffice c.grantEvent.id c.mandate.delegate c.mandate.jurisdiction ∧
  c.facts.facts.delegatedBy c.mandate.grantor c.mandate.delegate c.mandate.jurisdiction c.grantedAt

def OrdinaryModeByCanon131p2 (c : PowerOriginCase)
    (mode : OrdinaryMode) : Prop :=
  c.ordinaryMode = mode ∧
  ∃ law, c.applicableLawAt law c.instant ∧
    c.attachesPowerToOffice law c.officePower.office c.officePower.jurisdiction c.officePower.powerKind ∧
    c.modeEstablishedByLaw law c.officePower.office c.officePower.jurisdiction c.officePower.powerKind mode

theorem ordinary_power_needs_office_and_law
    (c : PowerOriginCase) (held : HoldsOrdinaryPowerByCanon131p1 c) :
    c.officePower.attachedByLaw ∧
      c.facts.facts.officeHeld c.holder c.officePower.office c.instant :=
  held.2

theorem proper_and_vicarious_modes_are_disjoint
    (c : PowerOriginCase) :
    ¬ (OrdinaryModeByCanon131p2 c .proper ∧
      OrdinaryModeByCanon131p2 c .vicarious) := by
  intro both
  have same := both.1.1.symm.trans both.2.1
  cases same

/-- The evidentiary duty falls on the claimant even where no real
grant exists. An assertion of delegation is distinct from an actual
grant and from the proof supplied in support of that assertion. -/
structure DelegationClaimCase where
  facts : CoherentFacts
  assertion : Act
  assertionEvent : Event
  eventLink : assertion.event = assertionEvent.id
  coherentAssertion : actCoherent facts assertion
  coherentEvent : eventCoherent facts assertionEvent
  claimant : SubjectId
  claimedMandate : Mandate
  actor : facts.facts.participant assertion.id claimant .actor
  personallyClaimsDelegation : ActId → SubjectId → Mandate → Prop
  delegationProof : Option String
  proofSubmittedForClaimant : String → SubjectId → ActId → Prop
  proofEstablishesClaimedGrant : String → Mandate → ActId → Prop
  proofSurveyComplete : Prop

def BearsDelegationProofBurdenByCanon131p3 (c : DelegationClaimCase) : Prop :=
  c.claimant = c.claimedMandate.delegate ∧
    c.personallyClaimsDelegation c.assertion.id c.claimant c.claimedMandate

def DelegationBurdenMetByCanon131p3 (c : DelegationClaimCase) : Prop :=
  BearsDelegationProofBurdenByCanon131p3 c ∧
  ∃ proof, c.proofSubmittedForClaimant proof c.claimant c.assertion.id ∧
    c.proofEstablishesClaimedGrant proof c.claimedMandate c.assertion.id

def DelegationBurdenUnmetByCanon131p3 (c : DelegationClaimCase) : Prop :=
  BearsDelegationProofBurdenByCanon131p3 c ∧ c.proofSurveyComplete ∧
    ¬ DelegationBurdenMetByCanon131p3 c

theorem bare_delegation_claim_does_not_meet_burden
    (c : DelegationClaimCase)
    (none : ∀ proof, ¬ c.proofSubmittedForClaimant proof c.claimant c.assertion.id) :
    ¬ DelegationBurdenMetByCanon131p3 c := by
  intro met
  rcases met.2 with ⟨proof,submitted,_⟩
  exact none proof submitted

/-- C.132 §1 concerns every habitual faculty, including one given to
an individual with no ordinary office. The applicable delegated-power
regime is distinct from actual compliant exercise. -/
structure HabitualFacultyGrant where
  facts : CoherentFacts
  mandate : Mandate
  faculty : JurisdictionId
  facultyMatches : faculty = mandate.jurisdiction
  grantEvent : Event
  grantOccurred : eventCoherent facts grantEvent
  habitualGrant : EventId → SubjectId → SubjectId → JurisdictionId → Prop
  identifiedHabitualGrant : habitualGrant grantEvent.id mandate.grantor mandate.delegate faculty

def GovernedAsDelegatedByCanon132p1 (c : HabitualFacultyGrant) : Prop :=
  c.habitualGrant c.grantEvent.id c.mandate.grantor c.mandate.delegate c.faculty

def MeetsDelegatedExecutionGroundByCanon132p1 (c : HabitualFacultyGrant)
    (act : ActId) (affected : SubjectId) (time : Instant) : Prop :=
  GovernedAsDelegatedByCanon132p1 c ∧ delegatedExecutionGround c.facts c.mandate act affected time

theorem canon132p1_habitual_faculty_uses_delegated_execution_ground
    (c : HabitualFacultyGrant) (act : ActId) (affected : SubjectId)
    (time : Instant)
    (ground : delegatedExecutionGround c.facts c.mandate act affected time) :
    MeetsDelegatedExecutionGroundByCanon132p1 c act affected time :=
  ⟨c.identifiedHabitualGrant,ground⟩

structure HabitualFacultyCase where
  grant : HabitualFacultyGrant
  grantToOrdinary : PhysicalPersonId
  mandateToOrdinary : grant.mandate.delegate = .physical grantToOrdinary
  governance : InstitutionId
  ordinaryOfGovernance : PhysicalPersonId → InstitutionId → Instant → Prop
  ordinaryAtGrant : ordinaryOfGovernance grantToOrdinary governance grant.grantEvent.occurredAt
  expiryOfPredecessorAuthority : Instant
  authorityExpires : PhysicalPersonId → InstitutionId → Instant → Prop
  actualAuthorityExpiry : authorityExpires grantToOrdinary governance expiryOfPredecessorAuthority
  expiryAfterGrant : grant.grantEvent.occurredAt.tick ≤ expiryOfPredecessorAuthority.tick
  facultyOtherwiseOperativeAt : JurisdictionId → Instant → Prop
  successor : PhysicalPersonId
  successionAt : Instant
  succeedsInGovernance : PhysicalPersonId → PhysicalPersonId → InstitutionId → Instant → Prop
  grantReviewComplete : Prop
  personallySelected : EventId → PhysicalPersonId → JurisdictionId → Prop
  expressContraryGrantTerm : EventId → JurisdictionId → Prop
  begunExercise : Prop

def HabitualFacultyCase.grantedPersonallyForQualifications (c : HabitualFacultyCase) : Prop :=
  c.personallySelected c.grant.grantEvent.id c.grantToOrdinary c.grant.faculty

def HabitualFacultyCase.expressContraryGrant (c : HabitualFacultyCase) : Prop :=
  c.expressContraryGrantTerm c.grant.grantEvent.id c.grant.faculty

/-- Expiry of the ordinary's authority is not itself expiry of an
otherwise operative habitual faculty, subject to the two grant exceptions. -/
def SurvivesAuthorityExpiryByCanon132p2 (c : HabitualFacultyCase) : Prop :=
  c.grantReviewComplete ∧ ¬ c.expressContraryGrant ∧
    ¬ c.grantedPersonallyForQualifications ∧
    c.facultyOtherwiseOperativeAt c.grant.faculty c.expiryOfPredecessorAuthority

def TransfersToSuccessorByCanon132p2 (c : HabitualFacultyCase) : Prop :=
  SurvivesAuthorityExpiryByCanon132p2 c ∧
    c.expiryOfPredecessorAuthority.tick ≤ c.successionAt.tick ∧
    c.ordinaryOfGovernance c.successor c.governance c.successionAt ∧
    c.succeedsInGovernance c.grantToOrdinary c.successor c.governance c.successionAt ∧
    c.facultyOtherwiseOperativeAt c.grant.faculty c.successionAt

theorem begun_exercise_does_not_defeat_successor_transfer
    (c : HabitualFacultyCase) (_begun : c.begunExercise)
    (survives : SurvivesAuthorityExpiryByCanon132p2 c)
    (after : c.expiryOfPredecessorAuthority.tick ≤ c.successionAt.tick)
    (ordinary : c.ordinaryOfGovernance c.successor c.governance c.successionAt)
    (actualSuccessor : c.succeedsInGovernance c.grantToOrdinary c.successor c.governance c.successionAt)
    (operative : c.facultyOtherwiseOperativeAt c.grant.faculty c.successionAt) :
    TransfersToSuccessorByCanon132p2 c :=
  ⟨survives, after, ordinary, actualSuccessor, operative⟩

theorem personal_qualification_blocks_default_faculty_transfer
    (c : HabitualFacultyCase)
    (personal : c.grantedPersonallyForQualifications) :
    ¬ TransfersToSuccessorByCanon132p2 c := by
  intro transferred
  exact transferred.1.2.2.1 personal

structure MandateExecutionCase where
  facts : CoherentFacts
  mandate : Mandate
  act : ActId
  performedAct : Act
  event : Event
  actIdentity : performedAct.id = act
  actEvent : performedAct.event = event.id
  coherentAct : actCoherent facts performedAct
  coherentEvent : eventCoherent facts event
  instant : Instant
  eventTime : event.occurredAt = instant
  actualSubjectMatter : ActId → String → Prop
  permitsSubjectMatter : Mandate → String → Prop
  matterScopeCoherent : mandate.coversMatter act ↔
    ∀ matter, actualSubjectMatter act matter → permitsSubjectMatter mandate matter
  affected : SubjectId
  actuallyAffects : ActId → SubjectId → Prop
  identifiedAffected : actuallyAffects act affected
  scopeSurveyComplete : Prop
  manner : String
  mannerOfActualAct : ActId → String → Prop
  actualManner : mannerOfActualAct act manner
  specifiedManner : Option String
  prescribedManner : Mandate → ActId → String → Prop
  compliesWithManner : String → String → Prop
  prescribedForValidityBy : SubjectId → Mandate → ActId → String → Prop
  mannerSurveyComplete : Prop
  actor : facts.facts.participant act mandate.delegate .actor
  actualDelegation : facts.facts.delegatedBy mandate.grantor
    mandate.delegate mandate.jurisdiction instant

/-- Nihil agit concerns lack of delegated legal effect; the actual
recorded event is not undone. Scope is checked against all affected
persons and actual subject matter, not only a selected affected subject. -/
inductive NoDelegatedActByCanon133p1 (c : MandateExecutionCase) : Prop where
  | matter : ¬ c.mandate.coversMatter c.act → NoDelegatedActByCanon133p1 c
  | person (p : SubjectId) : c.actuallyAffects c.act p →
      ¬ c.mandate.coversPerson p → NoDelegatedActByCanon133p1 c

def WithinIdentifiedScopeByCanon133p1 (c : MandateExecutionCase) : Prop :=
  c.scopeSurveyComplete ∧ c.mandate.coversMatter c.act ∧
    ∀ p, c.actuallyAffects c.act p → c.mandate.coversPerson p

theorem outside_person_scope_produces_no_delegated_act
    (c : MandateExecutionCase)
    (outside : ¬ c.mandate.coversPerson c.affected) :
    NoDelegatedActByCanon133p1 c := .person c.affected c.identifiedAffected outside

theorem matter_or_person_excess_blocks_existing_delegated_ground
    (c : MandateExecutionCase)
    (excess : NoDelegatedActByCanon133p1 c) :
    ¬ (∀ p, c.actuallyAffects c.act p →
      delegatedExecutionGround c.facts c.mandate c.act p c.instant) := by
  intro ground
  cases excess with
  | matter outside => exact outside (ground c.affected c.identifiedAffected).2.2.2.1
  | person p actual outside => exact outside (ground p actual).2.2.2.2.1

def MannerAloneExceedsByCanon133p2 (c : MandateExecutionCase) : Prop :=
  ∃ prescribed, c.prescribedManner c.mandate c.act prescribed ∧
    ¬ c.compliesWithManner c.manner prescribed ∧
    c.prescribedForValidityBy c.mandate.grantor c.mandate c.act prescribed

/-- If the act is within delegated matter/person scope, a manner-only
difference does not itself exceed the mandate unless the delegator
prescribed the violated manner for validity. -/
def DifferentMannerDoesNotExceedByCanon133p2 (c : MandateExecutionCase) : Prop :=
  WithinIdentifiedScopeByCanon133p1 c ∧
  (∃ prescribed, c.prescribedManner c.mandate c.act prescribed ∧
    ¬ c.compliesWithManner c.manner prescribed) ∧
  c.mannerSurveyComplete ∧ ¬ MannerAloneExceedsByCanon133p2 c

theorem different_nonvalidity_manner_does_not_exceed_mandate
    (c : MandateExecutionCase)
    (noValidityManner : ∀ prescribed,
      c.prescribedManner c.mandate c.act prescribed →
      ¬ c.prescribedForValidityBy c.mandate.grantor c.mandate c.act prescribed) :
    ¬ MannerAloneExceedsByCanon133p2 c := by
  rintro ⟨prescribed,actual,_,validity⟩
  exact noValidityManner prescribed actual validity

theorem wrong_validity_manner_exceeds_mandate
    (c : MandateExecutionCase) (required : String)
    (specified : c.prescribedManner c.mandate c.act required)
    (wrong : ¬ c.compliesWithManner c.manner required)
    (validity : c.prescribedForValidityBy c.mandate.grantor c.mandate c.act required) :
    MannerAloneExceedsByCanon133p2 c :=
  ⟨required, specified, wrong, validity⟩

end CanonLaw.Stage4.GovernancePowerRules
