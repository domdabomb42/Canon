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
  act : ActId
  exerciser : SubjectId
  jurisdiction : JurisdictionId
  instant : Instant
  actor : facts.facts.participant act exerciser .actor
  exerciseForum : Forum
  lawRecognizesExternally : VersionId → ActId → Prop
  selectedException : Option VersionId

def ExternallyRecognizedByCanon130 (c : ForumExerciseCase) : Prop :=
  c.exerciseForum = .external ∨
    (c.exerciseForum = .internal ∧
      ∃ law, c.selectedException = some law ∧
        c.lawRecognizesExternally law c.act)

theorem internal_only_exercise_without_specific_law_not_recognized_externally
    (c : ForumExerciseCase)
    (internal : c.exerciseForum = .internal)
    (noException : c.selectedException = none) :
    ¬ ExternallyRecognizedByCanon130 c := by
  intro recognized
  rcases recognized with external | ⟨_, law, selected, _⟩
  · rw [internal] at external
    cases external
  · rw [noException] at selected
    cases selected

theorem explicit_law_can_recognize_internal_exercise_externally
    (c : ForumExerciseCase) (law : VersionId)
    (internal : c.exerciseForum = .internal)
    (selected : c.selectedException = some law)
    (recognizes : c.lawRecognizesExternally law c.act) :
    ExternallyRecognizedByCanon130 c :=
  Or.inr ⟨internal, law, selected, recognizes⟩

inductive OrdinaryMode where | proper | vicarious deriving DecidableEq

structure PowerOriginCase where
  facts : CoherentFacts
  holder : PhysicalPersonId
  officePower : OrdinaryOfficePower
  mandate : Mandate
  instant : Instant
  ordinaryMode : OrdinaryMode
  conferredByPersonNotOffice : Prop
  delegationClaimant : SubjectId
  claimsDelegation : SubjectId → SubjectId → JurisdictionId → Prop
  actualClaim : claimsDelegation delegationClaimant
    mandate.delegate mandate.jurisdiction
  delegationProof : Option String
  proofEstablishesGrant : String → Mandate → Prop

def OrdinaryByCanon131p1 (c : PowerOriginCase) : Prop :=
  ordinaryGround c.facts c.holder c.officePower c.instant

def DelegatedByCanon131p1 (c : PowerOriginCase) : Prop :=
  c.conferredByPersonNotOffice ∧
  c.facts.facts.delegatedBy c.mandate.grantor c.mandate.delegate
    c.mandate.jurisdiction c.instant

def OrdinaryModeByCanon131p2 (c : PowerOriginCase)
    (mode : OrdinaryMode) : Prop :=
  OrdinaryByCanon131p1 c ∧ c.ordinaryMode = mode

theorem ordinary_power_needs_office_and_law
    (c : PowerOriginCase) (ordinary : OrdinaryByCanon131p1 c) :
    c.officePower.attachedByLaw ∧
      c.facts.facts.officeHeld c.holder c.officePower.office c.instant :=
  ordinary

theorem proper_and_vicarious_modes_are_disjoint
    (c : PowerOriginCase) :
    ¬ (OrdinaryModeByCanon131p2 c .proper ∧
      OrdinaryModeByCanon131p2 c .vicarious) := by
  intro both
  have same := both.1.2.symm.trans both.2.2
  cases same

def DelegationBurdenMetByCanon131p3 (c : PowerOriginCase) : Prop :=
  ∃ proof, c.delegationProof = some proof ∧
    c.proofEstablishesGrant proof c.mandate ∧
    DelegatedByCanon131p1 c

theorem bare_delegation_claim_does_not_meet_burden
    (c : PowerOriginCase) (none : c.delegationProof = none) :
    ¬ DelegationBurdenMetByCanon131p3 c := by
  intro met
  rcases met with ⟨proof, selected, _, _⟩
  rw [none] at selected
  cases selected

structure HabitualFacultyCase where
  facts : CoherentFacts
  mandate : Mandate
  faculty : JurisdictionId
  facultyMatches : faculty = mandate.jurisdiction
  grantToOrdinary : PhysicalPersonId
  mandateToOrdinary : mandate.delegate = .physical grantToOrdinary
  office : OfficeId
  officePower : OrdinaryOfficePower
  powerOffice : officePower.office = office
  grantedAt : Instant
  expiryOfPredecessorAuthority : Instant
  successor : PhysicalPersonId
  successionAt : Instant
  predecessorHeld : facts.facts.officeHeld grantToOrdinary office grantedAt
  successorHeld : facts.facts.officeHeld successor office successionAt
  predecessorOrdinary : ordinaryGround facts grantToOrdinary
    officePower grantedAt
  successorOrdinary : ordinaryGround facts successor
    officePower successionAt
  habitualGrant : SubjectId → PhysicalPersonId → JurisdictionId → Prop
  actualGrant : habitualGrant mandate.grantor grantToOrdinary faculty
  grantRecordedAsDelegation :
    facts.facts.delegatedBy mandate.grantor mandate.delegate
      mandate.jurisdiction grantedAt
  grantedPersonallyForQualifications : Prop
  expressContraryGrant : Prop
  begunExercise : Prop

def GovernedAsDelegatedByCanon132p1 (c : HabitualFacultyCase)
    (act : ActId) (affected : SubjectId) (time : Instant) : Prop :=
  delegatedExecutionGround c.facts c.mandate act affected time

theorem canon132p1_habitual_faculty_uses_delegated_execution_ground
    (c : HabitualFacultyCase) (act : ActId) (affected : SubjectId)
    (time : Instant)
    (ground : delegatedExecutionGround c.facts c.mandate act affected time) :
    GovernedAsDelegatedByCanon132p1 c act affected time := ground

def TransfersToSuccessorByCanon132p2 (c : HabitualFacultyCase) : Prop :=
  ¬ c.expressContraryGrant ∧
  ¬ c.grantedPersonallyForQualifications ∧
  c.expiryOfPredecessorAuthority.tick ≤ c.successionAt.tick ∧
  c.facts.facts.officeHeld c.successor c.office c.successionAt

theorem begun_exercise_does_not_defeat_successor_transfer
    (c : HabitualFacultyCase) (_begun : c.begunExercise)
    (noContrary : ¬ c.expressContraryGrant)
    (notPersonal : ¬ c.grantedPersonallyForQualifications)
    (after : c.expiryOfPredecessorAuthority.tick ≤ c.successionAt.tick) :
    TransfersToSuccessorByCanon132p2 c :=
  ⟨noContrary, notPersonal, after, c.successorHeld⟩

theorem personal_qualification_blocks_default_faculty_transfer
    (c : HabitualFacultyCase)
    (personal : c.grantedPersonallyForQualifications) :
    ¬ TransfersToSuccessorByCanon132p2 c := by
  intro transferred
  exact transferred.2.1 personal

structure MandateExecutionCase where
  facts : CoherentFacts
  mandate : Mandate
  act : ActId
  affected : SubjectId
  instant : Instant
  manner : String
  specifiedManner : Option String
  mannerRequiredForValidity : Prop
  actor : facts.facts.participant act mandate.delegate .actor
  actualDelegation : facts.facts.delegatedBy mandate.grantor
    mandate.delegate mandate.jurisdiction instant

inductive NoDelegatedActByCanon133p1 (c : MandateExecutionCase) : Prop where
  | matter : ¬ c.mandate.coversMatter c.act →
      NoDelegatedActByCanon133p1 c
  | person : ¬ c.mandate.coversPerson c.affected →
      NoDelegatedActByCanon133p1 c

theorem outside_person_scope_produces_no_delegated_act
    (c : MandateExecutionCase)
    (outside : ¬ c.mandate.coversPerson c.affected) :
    NoDelegatedActByCanon133p1 c := .person outside

theorem matter_or_person_excess_blocks_existing_delegated_ground
    (c : MandateExecutionCase)
    (excess : NoDelegatedActByCanon133p1 c) :
    ¬ delegatedExecutionGround c.facts c.mandate c.act
      c.affected c.instant := by
  intro ground
  cases excess with
  | matter outside => exact outside ground.2.2.2.1
  | person outside => exact outside ground.2.2.2.2.1

def MannerAloneExceedsByCanon133p2 (c : MandateExecutionCase) : Prop :=
  ∃ required, c.specifiedManner = some required ∧
    c.manner ≠ required ∧ c.mannerRequiredForValidity

theorem different_nonvalidity_manner_does_not_exceed_mandate
    (c : MandateExecutionCase)
    (notValidity : ¬ c.mannerRequiredForValidity) :
    ¬ MannerAloneExceedsByCanon133p2 c := by
  intro exceeds
  rcases exceeds with ⟨_, _, _, validity⟩
  exact notValidity validity

theorem wrong_validity_manner_exceeds_mandate
    (c : MandateExecutionCase) (required : String)
    (specified : c.specifiedManner = some required)
    (wrong : c.manner ≠ required)
    (validity : c.mannerRequiredForValidity) :
    MannerAloneExceedsByCanon133p2 c :=
  ⟨required, specified, wrong, validity⟩

end CanonLaw.Stage4.GovernancePowerRules
