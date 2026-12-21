import CanonLaw.Sources.Identity
import CanonLaw.Stage4.Offices
import CanonLaw.Core.Relations

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.150, 156, 187–188. These effects concern identified offices and acts.
They do not decide whether a particular legislative version is in force. -/
namespace CanonLaw.Stage4.SimpleOfficeNorms

open CanonLaw.Ontology
open CanonLaw.Stage4.Offices

/-- The relevant status is valid priestly ordination already received at
the time of conferral, independently of permission to exercise orders. -/
structure ConferralCase where
  provision : OfficeProvision
  facts : CoherentFacts
  conferralAct : ActId
  instant : Instant
  actualConferral : ActId → OfficeId → PhysicalPersonId → Instant → Prop
  priestAt : PhysicalPersonId → Instant → Prop
  fullCareOfSouls : OfficeId → Instant → Prop
  priestlyExerciseRequiredForCare : OfficeId → Instant → Prop

def ActualConferralByCanon150 (c : ConferralCase) : Prop :=
  (∃ event, c.facts.actEvent c.conferralAct = some event ∧
    c.facts.facts.eventOccurred event c.instant) ∧
  c.actualConferral c.conferralAct c.provision.office.identity c.provision.candidate c.instant

def CannotValidlyConferByCanon150 (c : ConferralCase) : Prop :=
  c.fullCareOfSouls c.provision.office.identity c.instant ∧
  c.priestlyExerciseRequiredForCare c.provision.office.identity c.instant ∧
  ¬ c.priestAt c.provision.candidate c.instant

/-- The prohibition is distinct from an invalid conferral that actually occurs. -/
inductive InvalidByCanon150 (c : ConferralCase) : Prop where
  | unordained : ActualConferralByCanon150 c →
      CannotValidlyConferByCanon150 c → InvalidByCanon150 c

theorem canon150_excludes_unordained (c : ConferralCase)
    (actual : ActualConferralByCanon150 c)
    (care : c.fullCareOfSouls c.provision.office.identity c.instant)
    (requires : c.priestlyExerciseRequiredForCare c.provision.office.identity c.instant)
    (notPriest : ¬ c.priestAt c.provision.candidate c.instant) :
    InvalidByCanon150 c :=
  .unordained actual ⟨care,requires,notPriest⟩

theorem canon150_invalidation_requires_both_office_conditions
    (c : ConferralCase) (h : InvalidByCanon150 c) :
    c.fullCareOfSouls c.provision.office.identity c.instant ∧
    c.priestlyExerciseRequiredForCare c.provision.office.identity c.instant := by
  cases h with
  | unordained _ barred => exact ⟨barred.1,barred.2.1⟩

theorem canon150_no_invalidation_for_priest (c : ConferralCase)
    (priest : c.priestAt c.provision.candidate c.instant) :
    ¬ InvalidByCanon150 c := by
  intro invalid
  cases invalid with
  | unordained _ barred => exact barred.2.2 priest

/-- C.151 applies without a statutory fixed period. The actual vacancy,
feasibility and grave cause are assessed for each relevant interval. -/
structure SoulCareVacancy where
  facts : CoherentFacts
  office : OfficeId
  authority : SubjectId
  vacancy : Event
  vacancyOccurred : eventCoherent facts vacancy
  legallyVacant : EventId → OfficeId → Prop
  actualVacancy : legallyVacant vacancy.id office
  assessmentTime : Instant
  assessmentAfterVacancy : vacancy.occurredAt.tick ≤ assessmentTime.tick
  caresForSouls : OfficeId → Instant → Prop
  feasibleProvisionAt : SubjectId → OfficeId → EventId → Instant → Prop
  provisionFillsVacancy : ActId → OfficeId → EventId → Instant → Prop
  graveCauseJustifiesDelay : SubjectId → OfficeId → EventId → Instant → Prop
  provisionSurveyComplete : EventId → Instant → Prop
  deferralSurveyComplete : Prop

def Canon151Duty (c : SoulCareVacancy) : Prop :=
  c.caresForSouls c.office c.vacancy.occurredAt

def ActualProvisionByCanon151 (c : SoulCareVacancy) (byTime : Instant) : Prop :=
  ∃ act event time, c.facts.actEvent act = some event ∧
    c.facts.facts.eventOccurred event time ∧ time.tick ≤ byTime.tick ∧
    c.provisionFillsVacancy act c.office c.vacancy.id time

def Canon151Deferred (c : SoulCareVacancy) (time : Instant) : Prop :=
  c.vacancy.occurredAt.tick ≤ time.tick ∧ time.tick < c.assessmentTime.tick ∧
  c.feasibleProvisionAt c.authority c.office c.vacancy.id time ∧
  c.provisionSurveyComplete c.vacancy.id time ∧ ¬ ActualProvisionByCanon151 c time

def Canon151DutySatisfied (c : SoulCareVacancy) : Prop :=
  Canon151Duty c → c.deferralSurveyComplete ∧
    ∀ time, Canon151Deferred c time →
      c.graveCauseJustifiesDelay c.authority c.office c.vacancy.id time

theorem canon151_unjustified_delay_violates_duty (c : SoulCareVacancy)
    (time : Instant) (care : Canon151Duty c) (delay : Canon151Deferred c time)
    (noCause : ¬ c.graveCauseJustifiesDelay c.authority c.office c.vacancy.id time) :
    ¬ Canon151DutySatisfied c :=
  fun compliance => noCause ((compliance care).2 time delay)

theorem canon151_grave_cause_satisfies_this_condition (c : SoulCareVacancy)
    (survey : c.deferralSurveyComplete)
    (cause : ∀ time, Canon151Deferred c time →
      c.graveCauseJustifiesDelay c.authority c.office c.vacancy.id time) :
    Canon151DutySatisfied c :=
  fun _ => ⟨survey,cause⟩

theorem canon151_no_delay_satisfies_this_condition (c : SoulCareVacancy)
    (survey : c.deferralSurveyComplete) (timely : ∀ time, ¬ Canon151Deferred c time) :
    Canon151DutySatisfied c :=
  fun _ => ⟨survey,fun time delay => (timely time delay).elim⟩

theorem canon151_at_first_feasible_instant_not_delayed
    (c : SoulCareVacancy) (first : Instant)
    (provided : ActualProvisionByCanon151 c first) : ¬ Canon151Deferred c first :=
  fun delay => delay.2.2.2.2 provided

structure ProvisionWriting where
  provisionAct : ActId
  office : OfficeId
  candidate : PhysicalPersonId
  authority : SubjectId
  textId : String
  recordedAt : Instant

structure WritingModel where
  recorded : ProvisionWriting → Prop

structure ProvisionWritingCase where
  provision : OfficeProvision
  facts : CoherentFacts
  act : ActId
  provisionTime : Instant
  reviewedAt : Instant
  reviewAfterProvision : provisionTime.tick ≤ reviewedAt.tick
  officeProvisionFor : ActId → OfficeId → PhysicalPersonId → SubjectId → Instant → Prop

def Canon156Duty (c : ProvisionWritingCase) : Prop :=
  (∃ event, c.facts.actEvent c.act = some event ∧
    c.facts.facts.eventOccurred event c.provisionTime) ∧
  c.officeProvisionFor c.act c.provision.office.identity c.provision.candidate
    c.provision.authority c.provisionTime

def recordsProvision (w : ProvisionWriting) (c : ProvisionWritingCase) : Prop :=
  w.provisionAct = c.act ∧ w.office = c.provision.office.identity ∧
  w.candidate = c.provision.candidate ∧ w.authority = c.provision.authority ∧
  w.recordedAt.tick ≤ c.reviewedAt.tick

def canon156Written (m : WritingModel) (c : ProvisionWritingCase) : Prop :=
  ∃ w, m.recorded w ∧ recordsProvision w c

/-- An actual provision must be recorded in writing. Missing writing is
a compliance defect; this canon does not itself state invalidity. -/
def Canon156DutySatisfied (m : WritingModel) (c : ProvisionWritingCase) : Prop :=
  Canon156Duty c → canon156Written m c

theorem matching_record_fulfills_canon156 (m : WritingModel)
    (c : ProvisionWritingCase) (w : ProvisionWriting)
    (recorded : m.recorded w) (same : recordsProvision w c) :
    canon156Written m c := ⟨w, recorded, same⟩

theorem unrelated_records_do_not_fulfill_canon156 (m : WritingModel)
    (c : ProvisionWritingCase)
    (unrelated : ∀ w, m.recorded w → ¬ recordsProvision w c) :
    ¬ canon156Written m c := by
  rintro ⟨w, recorded, same⟩
  exact unrelated w recorded same

theorem completed_provision_without_matching_writing_violates_canon156
    (m : WritingModel) (c : ProvisionWritingCase)
    (completed : Canon156Duty c)
    (unrelated : ∀ w, m.recorded w → ¬ recordsProvision w c) :
    ¬ Canon156DutySatisfied m c := by
  intro satisfied
  exact unrelated_records_do_not_fulfill_canon156 m c unrelated (satisfied completed)

theorem matching_writing_satisfies_canon156 (m : WritingModel)
    (c : ProvisionWritingCase) (w : ProvisionWriting)
    (recorded : m.recorded w) (same : recordsProvision w c) :
    Canon156DutySatisfied m c :=
  fun _ => matching_record_fulfills_canon156 m c w recorded same

/-- C.157 gives a default free-conferral competence to a diocesan bishop
for an office in that bishop's own particular church. Bishop identity and
church location must be independently supplied. -/
structure BishopConferralCase where
  provision : OfficeProvision
  proposedConferral : ActId
  church : JuridicPersonId
  instant : Instant
  diocesanBishopOf : SubjectId → JuridicPersonId → Instant → Prop
  officeInChurch : OfficeId → JuridicPersonId → Instant → Prop
  applicableLaw : VersionId → ActId → SubjectId → OfficeId → JuridicPersonId → Instant → Prop
  explicitlyEstablishesOtherwise : VersionId → ActId → SubjectId → OfficeId → JuridicPersonId → Prop
  exceptionSurveyComplete : Prop

def HasExplicitContraryLawByCanon157 (c : BishopConferralCase) : Prop :=
  ∃ law, c.applicableLaw law c.proposedConferral c.provision.authority
    c.provision.office.identity c.church c.instant ∧
    c.explicitlyEstablishesOtherwise law c.proposedConferral c.provision.authority
      c.provision.office.identity c.church

def Canon157DefaultCompetence (c : BishopConferralCase) : Prop :=
  c.provision.route = .freeConferral ∧
  c.diocesanBishopOf c.provision.authority c.church c.instant ∧
  c.officeInChurch c.provision.office.identity c.church c.instant ∧
  c.exceptionSurveyComplete ∧ ¬ HasExplicitContraryLawByCanon157 c

/-- Feed the derived c.157 competence into the existing office provision
model without treating an unrelated supplied authority flag as proof. -/
def provisionWithCanon157Authority (c : BishopConferralCase) : OfficeProvision :=
  { c.provision with authorityCompetent := Canon157DefaultCompetence c }

theorem own_church_bishop_can_freely_confer (c : BishopConferralCase)
    (route : c.provision.route = .freeConferral)
    (bishop : c.diocesanBishopOf c.provision.authority c.church c.instant)
    (located : c.officeInChurch c.provision.office.identity c.church c.instant)
    (survey : c.exceptionSurveyComplete)
    (noException : ¬ HasExplicitContraryLawByCanon157 c) :
    Canon157DefaultCompetence c :=
  ⟨route, bishop, located, survey, noException⟩

theorem contrary_law_blocks_canon157_default (c : BishopConferralCase)
    (contrary : HasExplicitContraryLawByCanon157 c) :
    ¬ Canon157DefaultCompetence c := by
  intro competent
  exact competent.2.2.2.2 contrary

theorem outside_particular_church_blocks_canon157_default
    (c : BishopConferralCase)
    (outside : ¬ c.officeInChurch c.provision.office.identity c.church c.instant) :
    ¬ Canon157DefaultCompetence c := by
  intro competent
  exact outside competent.2.2.1

theorem bishop_default_and_other_grounds_support_provision
    (c : BishopConferralCase)
    (competence : Canon157DefaultCompetence c)
    (vacant : c.provision.officeVacant)
    (suitable : c.provision.candidateSuitable)
    (communion : c.provision.candidateInCommunion)
    (completed : c.provision.routeCompleted) :
    provisionGround (provisionWithCanon157Authority c) :=
  ⟨competence, vacant, suitable, communion, completed⟩

theorem contrary_law_blocks_canon157_provision_route
    (c : BishopConferralCase) (contrary : HasExplicitContraryLawByCanon157 c) :
    ¬ provisionGround (provisionWithCanon157Authority c) := by
  intro ground
  exact contrary_law_blocks_canon157_default c contrary ground.1

theorem missing_writing_is_possible (c : ProvisionWritingCase) :
    ∃ m : WritingModel, ¬ canon156Written m c := by
  exact ⟨⟨fun _ => False⟩, by
    intro h
    rcases h with ⟨_, impossible, _⟩
    exact impossible⟩

/-- C.187 concerns a holder's prospective faculty to resign; an actual
resignation is a separate case. Sui compos and the just cause are positive
facts for the same person, tenure, office and proposed act at the time. -/
structure ResignationEligibilityCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  office : OfficeId
  tenure : ActId
  act : ActId
  instant : Instant
  holder : facts.facts.officeHeld person office instant
  tenureHeldAt : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  actualTenure : tenureHeldAt tenure person office instant
  responsibleForSelfAt : PhysicalPersonId → Instant → Prop
  justCauseFor : ActId → ActId → PhysicalPersonId → OfficeId → Instant → Prop

structure ResignationCase extends ResignationEligibilityCase where
  actualEvent : EventId
  actualActEvent : facts.actEvent act = some actualEvent
  actualOccurrence : facts.facts.eventOccurred actualEvent instant
  actor : facts.facts.participant act (.physical person) .actor
  resignsFromTenure : ActId → ActId → PhysicalPersonId → OfficeId → Prop
  actualResignation : resignsFromTenure act tenure person office
  graveFearInflicted : EventId → PhysicalPersonId → Prop
  fearUnjustlyInflicted : EventId → PhysicalPersonId → Prop
  fearCausesResignation : EventId → PhysicalPersonId → ActId → ActId → OfficeId → Prop
  deceit : EventId → PhysicalPersonId → Prop
  deceitCausesResignation : EventId → PhysicalPersonId → ActId → ActId → OfficeId → Prop
  substantialErrorCauses : PhysicalPersonId → ActId → ActId → OfficeId → Instant → Prop
  simoniacResignation : PhysicalPersonId → ActId → ActId → OfficeId → Instant → Prop

/-- C.187 grants this permission; it does not say a resignation without a
just cause is valid or invalid. -/
def PermittedByCanon187 (c : ResignationEligibilityCase) : Prop :=
  c.responsibleForSelfAt c.person c.instant ∧ c.justCauseFor c.act c.tenure c.person c.office c.instant

theorem capable_holder_with_just_cause_may_resign (c : ResignationEligibilityCase)
    (capacity : c.responsibleForSelfAt c.person c.instant)
    (cause : c.justCauseFor c.act c.tenure c.person c.office c.instant) :
    PermittedByCanon187 c := ⟨capacity, cause⟩

/-- C.188 is an express invalidity rule for the actual resignation.
The same inflicted fear must be grave, unjust and causally responsible. -/
def GraveUnjustFearCausesResignation (c : ResignationCase) : Prop :=
  ∃ event time, c.facts.facts.eventOccurred event time ∧ time.tick ≤ c.instant.tick ∧
    c.graveFearInflicted event c.person ∧ c.fearUnjustlyInflicted event c.person ∧
    c.fearCausesResignation event c.person c.act c.tenure c.office

def DeceitCausesResignation (c : ResignationCase) : Prop :=
  ∃ event time, c.facts.facts.eventOccurred event time ∧ time.tick ≤ c.instant.tick ∧
    c.deceit event c.person ∧ c.deceitCausesResignation event c.person c.act c.tenure c.office

def SubstantialErrorCausesResignation (c : ResignationCase) : Prop :=
  c.substantialErrorCauses c.person c.act c.tenure c.office c.instant

def SimoniacResignation (c : ResignationCase) : Prop :=
  c.simoniacResignation c.person c.act c.tenure c.office c.instant

inductive InvalidByCanon188 (c : ResignationCase) : Prop where
  | unjustFear : GraveUnjustFearCausesResignation c → InvalidByCanon188 c
  | fraud : DeceitCausesResignation c → InvalidByCanon188 c
  | substantialError : SubstantialErrorCausesResignation c → InvalidByCanon188 c
  | simony : SimoniacResignation c → InvalidByCanon188 c

theorem canon188_fear_requires_gravity_and_injustice (c : ResignationCase)
    (event : EventId) (time : Instant) (occurred : c.facts.facts.eventOccurred event time)
    (before : time.tick ≤ c.instant.tick)
    (gravity : c.graveFearInflicted event c.person)
    (injustice : c.fearUnjustlyInflicted event c.person)
    (caused : c.fearCausesResignation event c.person c.act c.tenure c.office) :
    InvalidByCanon188 c := .unjustFear ⟨event,time,occurred,before,gravity,injustice,caused⟩

theorem canon188_invalidity_routes (c : ResignationCase) (h : InvalidByCanon188 c) :
    GraveUnjustFearCausesResignation c ∨ DeceitCausesResignation c ∨
    SubstantialErrorCausesResignation c ∨ SimoniacResignation c := by
  cases h with
  | unjustFear fear => exact Or.inl fear
  | fraud fraud => exact Or.inr (Or.inl fraud)
  | substantialError error => exact Or.inr (Or.inr (Or.inl error))
  | simony simony => exact Or.inr (Or.inr (Or.inr simony))

theorem grave_fear_alone_does_not_trigger_canon188 (c : ResignationCase)
    (notUnjust : ∀ event, ¬ c.fearUnjustlyInflicted event c.person)
    (noFraud : ¬ DeceitCausesResignation c)
    (noError : ¬ SubstantialErrorCausesResignation c) (noSimony : ¬ SimoniacResignation c) :
    ¬ InvalidByCanon188 c := by
  intro h
  rcases canon188_invalidity_routes c h with fear | fraud | error | simony
  · obtain ⟨event,time,_,_,_,unjust,_⟩ := fear
    exact notUnjust event unjust
  · exact noFraud fraud
  · exact noError error
  · exact noSimony simony

theorem canon187_permission_does_not_cancel_canon188 (c : ResignationCase)
    (capacity : c.responsibleForSelfAt c.person c.instant)
    (cause : c.justCauseFor c.act c.tenure c.person c.office c.instant)
    (fraud : DeceitCausesResignation c) :
    PermittedByCanon187 c.toResignationEligibilityCase ∧ InvalidByCanon188 c :=
  ⟨⟨capacity, cause⟩, .fraud fraud⟩

/-- C.160 permits either timing mode and any nonempty slate for the holder
of the presentation right. Other canons may still constrain individual
candidates or deadlines. -/
inductive PresentationTiming where
  | simultaneous | successive
  deriving DecidableEq, Repr

/-- A college or group need not itself have juridic personality. -/
inductive Presenter where
  | physical : PhysicalPersonId → Presenter
  | juridic : JuridicPersonId → Presenter
  | group : InstitutionId → Presenter
  deriving DecidableEq, Repr

structure PresentationCase where
  office : OfficeId
  vacancy : EventId
  presenter : Presenter
  nominees : List PhysicalPersonId
  distinctNominees : nominees.Nodup
  timing : PresentationTiming
  nominationAt : PhysicalPersonId → Instant
  nominationAct : PhysicalPersonId → ActId
  nominationActor : PhysicalPersonId → SubjectId
  presenterAuthorized : ActId → SubjectId → Presenter → OfficeId → EventId → Instant → Prop
  collectivePresenter : Presenter → InstitutionId → Instant → Prop
  designatedByCollective : ActId → InstitutionId → PhysicalPersonId → OfficeId → EventId → Instant → Prop
  hasRight : Presenter → OfficeId → EventId → Instant → Prop
  isCollegeOrGroup : InstitutionId → Instant → Prop
  isMember : PhysicalPersonId → InstitutionId → Instant → Prop

def HoldsPresentationRightForSlate (c : PresentationCase) : Prop :=
  ∀ p ∈ c.nominees, c.hasRight c.presenter c.office c.vacancy (c.nominationAt p)

/-- Simultaneous and successive presentation of distinct nominees are both
permitted under the same right, provided the right remains held for each act. -/
def Canon160SlateAllowed (c : PresentationCase) : Prop :=
  HoldsPresentationRightForSlate c ∧ c.nominees ≠ []

def CollectiveMemberPresentation (c : PresentationCase) (p : PhysicalPersonId) : Prop :=
  ∃ college, c.collectivePresenter c.presenter college (c.nominationAt p) ∧
    c.isCollegeOrGroup college (c.nominationAt p) ∧
    c.isMember p college (c.nominationAt p) ∧
    c.designatedByCollective (c.nominationAct p) college p c.office c.vacancy (c.nominationAt p)

def SelfPresentation (c : PresentationCase) : Prop :=
  ∃ p, p ∈ c.nominees ∧
    (c.presenter = .physical p ∨
      (c.nominationActor p = .physical p ∧ ¬ CollectiveMemberPresentation c p))

def Canon160PresentationAllowed (c : PresentationCase) : Prop :=
  Canon160SlateAllowed c ∧
  (∀ p ∈ c.nominees, c.presenterAuthorized (c.nominationAct p) (c.nominationActor p)
    c.presenter c.office c.vacancy (c.nominationAt p)) ∧
  ¬ SelfPresentation c

theorem canon160_many_candidates_same_right (c : PresentationCase)
    (right : HoldsPresentationRightForSlate c)
    (nonempty : c.nominees ≠ []) : Canon160SlateAllowed c :=
  ⟨right, nonempty⟩

theorem canon160_self_presentation_forbidden (c : PresentationCase)
    (self : SelfPresentation c) : ¬ Canon160PresentationAllowed c :=
  fun allowed => allowed.2.2 self

theorem canon160_physical_holder_cannot_nominate_self
    (c : PresentationCase) (p : PhysicalPersonId)
    (presenter : c.presenter = .physical p) (listed : p ∈ c.nominees) :
    ¬ Canon160PresentationAllowed c :=
  canon160_self_presentation_forbidden c ⟨p,listed,Or.inl presenter⟩

theorem canon160_college_may_present_member
    (c : PresentationCase) (college : InstitutionId)
    (presenter : c.presenter = .group college)
    (selfActIsCollective : ∀ p ∈ c.nominees, c.nominationActor p = .physical p →
      CollectiveMemberPresentation c p)
    (authorized : ∀ p ∈ c.nominees, c.presenterAuthorized (c.nominationAct p)
      (c.nominationActor p) c.presenter c.office c.vacancy (c.nominationAt p))
    (right : HoldsPresentationRightForSlate c)
    (nonempty : c.nominees ≠ []) :
    Canon160PresentationAllowed c := by
  refine ⟨⟨right, nonempty⟩, authorized, ?_⟩
  rintro ⟨p,member,physical | ⟨actor,noCollective⟩⟩
  · rw [presenter] at physical
    cases physical
  · exact noCollective (selfActIsCollective p member actor)

theorem canon160_timing_independent (c : PresentationCase)
    (right : HoldsPresentationRightForSlate c)
    (nonempty : c.nominees ≠ []) :
    Canon160SlateAllowed { c with timing := .simultaneous } ∧
    Canon160SlateAllowed { c with timing := .successive } :=
  ⟨⟨right, nonempty⟩, ⟨right, nonempty⟩⟩

/-- C.194 removes an officeholder by law for one of three distinct factual
routes. A declaration for the latter routes is a separate institutional act. -/
inductive RemovalRoute where
  | clericalLoss | publicDefection | marriageAttempt
  deriving DecidableEq, Repr

/-- The legal loss routes referenced by c.290, distinct from the
unchanging sacramental character of valid sacred ordination. -/
inductive ClericalStateLossRoute where
  | judicialSentenceOfInvalidOrdination
  | administrativeDecreeOfInvalidOrdination
  | legitimatelyImposedDismissal
  | apostolicSeeRescript
  deriving Repr, DecidableEq

structure RemovalCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  office : OfficeId
  tenure : ActId
  heldTime : Instant
  assessmentTime : Instant
  heldOffice : facts.facts.officeHeld person office heldTime
  tenureHeldAt : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  actualPriorTenure : tenureHeldAt tenure person office heldTime
  tenureHeldImmediatelyBefore : ActId → PhysicalPersonId → OfficeId → Instant → Prop
  timeOrder : heldTime.tick ≤ assessmentTime.tick
  legallyEffectiveClericalStateLoss : ActId → EventId → PhysicalPersonId → Instant → ClericalStateLossRoute → Prop
  defectedFromCatholicFaith : EventId → PhysicalPersonId → Instant → Prop
  defectedFromChurchCommunion : EventId → PhysicalPersonId → Instant → Prop
  actualDefectionPublic : EventId → PhysicalPersonId → Instant → Prop
  attemptedMarriage : PhysicalPersonId → EventId → Prop
  civilOnlyAttempt : EventId → Prop

/-- A triggering ground must occur while the identified tenure is held,
no earlier than the recorded prior holding and by the assessment time. -/
def HeldTenureAtRemovalGroundByCanon194 (c : RemovalCase) (groundTime : Instant) : Prop :=
  c.heldTime.tick ≤ groundTime.tick ∧
  groundTime.tick ≤ c.assessmentTime.tick ∧
  c.tenureHeldImmediatelyBefore c.tenure c.person c.office groundTime

/-- C.194 section 1 n.1 needs proved legal loss of state, rather than
merely absence of a positive cleric status fact. The legal effectiveness
of the identified c.290 route is explicit evidence, pending its independent
source and application review. -/
def ActualClericalStateLossByCanon194p1i1 (c : RemovalCase) (time : Instant) : Prop :=
  ∃ act actEvent actTime lossEvent route earlier,
    c.facts.actEvent act = some actEvent ∧
    c.facts.facts.eventOccurred actEvent actTime ∧
    actTime.tick ≤ time.tick ∧
    c.facts.facts.eventOccurred lossEvent time ∧
    earlier.tick < time.tick ∧
    c.facts.facts.hasStatus c.person .cleric earlier ∧
    c.legallyEffectiveClericalStateLoss act lossEvent c.person time route

/-- Either actual defection must be publicly manifested in the same
identified event. The c.194 section 2 declaration is separate. -/
def ActualPublicDefectionEventByCanon194 (c : RemovalCase) (event : EventId) (time : Instant) : Prop :=
  c.facts.facts.eventOccurred event time ∧
    c.actualDefectionPublic event c.person time ∧
    (c.defectedFromCatholicFaith event c.person time ∨
      c.defectedFromChurchCommunion event c.person time)

def ActualPublicDefectionByCanon194p1i2 (c : RemovalCase) (time : Instant) : Prop :=
  ∃ event, ActualPublicDefectionEventByCanon194 c event time

def ActualMarriageAttemptEventByCanon194 (c : RemovalCase) (event : EventId) (time : Instant) : Prop :=
  c.attemptedMarriage c.person event ∧
    c.facts.facts.hasStatus c.person .cleric time ∧
    c.facts.facts.eventOccurred event time

def RemovalGroundAt (c : RemovalCase) (route : RemovalRoute) (groundTime : Instant) : Prop :=
  HeldTenureAtRemovalGroundByCanon194 c groundTime ∧
  match route with
  | .clericalLoss =>
      ActualClericalStateLossByCanon194p1i1 c groundTime
  | .publicDefection =>
      ActualPublicDefectionByCanon194p1i2 c groundTime
  | .marriageAttempt =>
      ∃ event, ActualMarriageAttemptEventByCanon194 c event groundTime

def RemovalGround (c : RemovalCase) (route : RemovalRoute) : Prop :=
  ∃ groundTime, RemovalGroundAt c route groundTime

def RemovedByCanon194 (c : RemovalCase) : Prop :=
  ∃ route, RemovalGround c route

theorem clerical_state_loss_removes_by_law (c : RemovalCase)
    (lost : RemovalGround c .clericalLoss) : RemovedByCanon194 c :=
  ⟨.clericalLoss, lost⟩

theorem public_defection_removes_by_law (c : RemovalCase)
    (defected : RemovalGround c .publicDefection) : RemovedByCanon194 c :=
  ⟨.publicDefection, defected⟩

theorem attempted_marriage_removes_by_law (c : RemovalCase)
    (attempted : RemovalGround c .marriageAttempt) : RemovedByCanon194 c :=
  ⟨.marriageAttempt, attempted⟩

theorem civil_only_marriage_attempt_still_removes (c : RemovalCase)
    (event : EventId) (eventTime : Instant)
    (attempted : c.attemptedMarriage c.person event)
    (_civilOnly : c.civilOnlyAttempt event)
    (cleric : c.facts.facts.hasStatus c.person .cleric eventTime)
    (occurred : c.facts.facts.eventOccurred event eventTime)
    (heldTenure : HeldTenureAtRemovalGroundByCanon194 c eventTime) :
    RemovedByCanon194 c :=
  attempted_marriage_removes_by_law c
    ⟨eventTime, heldTenure, event, attempted, cleric, occurred⟩

structure RemovalDeclaration where
  subject : PhysicalPersonId
  office : OfficeId
  tenure : ActId
  route : RemovalRoute
  groundEvent : EventId
  groundTime : Instant
  issuer : SubjectId
  act : ActId
  declarationEvent : EventId
  declaredAt : Instant

structure DeclarationModel where
  established : RemovalDeclaration → Prop
  competentFor : SubjectId → ActId → PhysicalPersonId → OfficeId → Instant → Prop

def DeclaredGroundEventByCanon194p2 (c : RemovalCase) (d : RemovalDeclaration) : Prop :=
  HeldTenureAtRemovalGroundByCanon194 c d.groundTime ∧
  match d.route with
  | .clericalLoss => False
  | .publicDefection => ActualPublicDefectionEventByCanon194 c d.groundEvent d.groundTime
  | .marriageAttempt => ActualMarriageAttemptEventByCanon194 c d.groundEvent d.groundTime

def ActualDeclarationOfSameRemovalByCanon194p2 (m : DeclarationModel) (c : RemovalCase)
    (route : RemovalRoute) (d : RemovalDeclaration) : Prop :=
  m.established d ∧ d.subject = c.person ∧ d.office = c.office ∧
  d.tenure = c.tenure ∧ d.route = route ∧ DeclaredGroundEventByCanon194p2 c d ∧
  c.facts.actEvent d.act = some d.declarationEvent ∧
  c.facts.facts.eventOccurred d.declarationEvent d.declaredAt ∧
  c.facts.facts.participant d.act d.issuer .actor ∧
  d.groundTime.tick ≤ d.declaredAt.tick ∧ d.declaredAt.tick ≤ c.assessmentTime.tick ∧
  m.competentFor d.issuer d.tenure d.subject d.office d.declaredAt

def HasCompetentDeclaration (m : DeclarationModel) (c : RemovalCase)
    (route : RemovalRoute) : Prop :=
  ∃ declaration, ActualDeclarationOfSameRemovalByCanon194p2 m c route declaration

/-- C.194 §2 requires a competent declaration for enforcement of routes 2
and 3. The first route has no such requirement in this provision. -/
def EnforceableUnderCanon194 (m : DeclarationModel) (c : RemovalCase)
    (route : RemovalRoute) : Prop :=
  RemovalGround c route ∧
  (route = .clericalLoss ∨ HasCompetentDeclaration m c route)

theorem public_defection_enforcement_needs_declaration
    (m : DeclarationModel) (c : RemovalCase)
    (h : EnforceableUnderCanon194 m c .publicDefection) :
    HasCompetentDeclaration m c .publicDefection := by
  rcases h.2 with impossible | declaration
  · cases impossible
  · exact declaration

theorem attempted_marriage_enforcement_needs_declaration
    (m : DeclarationModel) (c : RemovalCase)
    (h : EnforceableUnderCanon194 m c .marriageAttempt) :
    HasCompetentDeclaration m c .marriageAttempt := by
  rcases h.2 with impossible | declaration
  · cases impossible
  · exact declaration

theorem competent_declaration_enables_canon194_enforcement
    (m : DeclarationModel) (c : RemovalCase) (route : RemovalRoute)
    (ground : RemovalGround c route) (d : RemovalDeclaration)
    (declared : ActualDeclarationOfSameRemovalByCanon194p2 m c route d) :
    EnforceableUnderCanon194 m c route :=
  ⟨ground, Or.inr ⟨d, declared⟩⟩

theorem clerical_loss_needs_no_canon194_declaration
    (m : DeclarationModel) (c : RemovalCase)
    (ground : RemovalGround c .clericalLoss) :
    EnforceableUnderCanon194 m c .clericalLoss :=
  ⟨ground, Or.inl rfl⟩

theorem automatic_removal_need_not_be_enforceable
    (c : RemovalCase) (ground : RemovalGround c .publicDefection) :
    ∃ m : DeclarationModel,
      RemovedByCanon194 c ∧
      ¬ EnforceableUnderCanon194 m c .publicDefection := by
  let m : DeclarationModel := ⟨fun _ => False, fun _ _ _ _ _ => False⟩
  refine ⟨m, public_defection_removes_by_law c ground, ?_⟩
  intro enforceable
  obtain ⟨_, declaration⟩ :=
    public_defection_enforcement_needs_declaration m c enforceable
  exact declaration.1

end CanonLaw.Stage4.SimpleOfficeNorms
