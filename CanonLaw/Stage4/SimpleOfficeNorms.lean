import CanonLaw.Stage4.Offices
import CanonLaw.Core.Relations

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.150, 156, 187–188. These effects concern identified offices and acts.
They do not decide whether a particular legislative version is in force. -/
namespace CanonLaw.Stage4.SimpleOfficeNorms

open CanonLaw.Ontology
open CanonLaw.Stage4.Offices

/-- The priestly order required for full care of souls is more specific than
the existing general `ordainedAt` relation. The distinction is supplied. -/
structure ConferralCase where
  provision : OfficeProvision
  instant : Instant
  priestAt : PhysicalPersonId → Instant → Prop
  fullCareOfSouls : Prop
  priestlyExerciseRequired : Prop

/-- C.150 gives a sufficient invalidity condition; it does not make every
other conferral valid. -/
inductive InvalidByCanon150 (c : ConferralCase) : Prop where
  | unordained : c.fullCareOfSouls → c.priestlyExerciseRequired →
      ¬ c.priestAt c.provision.candidate c.instant → InvalidByCanon150 c

theorem canon150_excludes_unordained (c : ConferralCase)
    (care : c.fullCareOfSouls) (requires : c.priestlyExerciseRequired)
    (notPriest : ¬ c.priestAt c.provision.candidate c.instant) :
    InvalidByCanon150 c :=
  InvalidByCanon150.unordained care requires notPriest

theorem canon150_invalidation_requires_both_office_conditions
    (c : ConferralCase) (h : InvalidByCanon150 c) :
    c.fullCareOfSouls ∧ c.priestlyExerciseRequired := by
  cases h with
  | unordained care requires _ => exact ⟨care, requires⟩

theorem canon150_no_invalidation_for_priest (c : ConferralCase)
    (priest : c.priestAt c.provision.candidate c.instant) :
    ¬ InvalidByCanon150 c := by
  intro invalid
  cases invalid with
  | unordained _ _ notPriest => exact notPriest priest

/-- C.151 has no fixed statutory deadline. The earliest feasible instant is
a supplied contextual fact; an unfilled vacancy is evaluated at the case's
assessment instant. A grave cause is a separate contextual assessment. -/
structure SoulCareVacancy where
  office : OfficeId
  vacantSince : Instant
  firstFeasibleProvision : Instant
  assessmentTime : Instant
  provisionTime : Option Instant
  caresForSouls : Prop
  graveCause : Prop
  feasibleAfterVacancy : vacantSince.tick ≤ firstFeasibleProvision.tick
  assessmentAfterVacancy : vacantSince.tick ≤ assessmentTime.tick
  provisionObserved : ∀ t, provisionTime = some t → t.tick ≤ assessmentTime.tick

def Canon151DelayEndpoint (c : SoulCareVacancy) : Instant :=
  c.provisionTime.getD c.assessmentTime

def Canon151Deferred (c : SoulCareVacancy) : Prop :=
  c.firstFeasibleProvision.tick < (Canon151DelayEndpoint c).tick

/-- A care-of-souls provision may be deferred only with grave cause. This
does not decide what facts legally constitute a grave cause. -/
def Canon151DutySatisfied (c : SoulCareVacancy) : Prop :=
  c.caresForSouls → (Canon151Deferred c → c.graveCause)

theorem canon151_unjustified_delay_violates_duty (c : SoulCareVacancy)
    (care : c.caresForSouls) (delay : Canon151Deferred c)
    (noCause : ¬ c.graveCause) : ¬ Canon151DutySatisfied c := by
  intro duty
  exact noCause (duty care delay)

theorem canon151_grave_cause_satisfies_this_condition (c : SoulCareVacancy)
    (cause : c.graveCause) : Canon151DutySatisfied c := by
  intro _ _
  exact cause

theorem canon151_no_delay_satisfies_this_condition (c : SoulCareVacancy)
    (timely : ¬ Canon151Deferred c) : Canon151DutySatisfied c := by
  intro _ delay
  exact False.elim (timely delay)

theorem canon151_at_first_feasible_instant_not_delayed (c : SoulCareVacancy)
    (provided : c.provisionTime = some c.firstFeasibleProvision) :
    ¬ Canon151Deferred c := by
  simp [Canon151Deferred, Canon151DelayEndpoint, provided]

/-- A written witness must identify this same office, candidate and
provisioning authority. A document for another act does not fulfill c.156. -/
structure ProvisionWriting where
  office : OfficeId
  candidate : PhysicalPersonId
  authority : SubjectId
  textId : String

structure WritingModel where
  recorded : ProvisionWriting → Prop

def recordsProvision (w : ProvisionWriting) (p : OfficeProvision) : Prop :=
  w.office = p.office.identity ∧
  w.candidate = p.candidate ∧ w.authority = p.authority

def canon156Written (m : WritingModel) (p : OfficeProvision) : Prop :=
  ∃ w, m.recorded w ∧ recordsProvision w p

/-- The duty attaches to an actual completed office provision. -/
def Canon156DutySatisfied (m : WritingModel) (p : OfficeProvision) : Prop :=
  p.routeCompleted → canon156Written m p

theorem matching_record_fulfills_canon156 (m : WritingModel)
    (p : OfficeProvision) (w : ProvisionWriting)
    (recorded : m.recorded w) (same : recordsProvision w p) :
    canon156Written m p := ⟨w, recorded, same⟩

theorem unrelated_records_do_not_fulfill_canon156 (m : WritingModel)
    (p : OfficeProvision)
    (unrelated : ∀ w, m.recorded w → ¬ recordsProvision w p) :
    ¬ canon156Written m p := by
  intro compliant
  rcases compliant with ⟨w, recorded, same⟩
  exact unrelated w recorded same

theorem completed_provision_without_matching_writing_violates_canon156
    (m : WritingModel) (p : OfficeProvision)
    (completed : p.routeCompleted)
    (unrelated : ∀ w, m.recorded w → ¬ recordsProvision w p) :
    ¬ Canon156DutySatisfied m p := by
  intro satisfied
  exact unrelated_records_do_not_fulfill_canon156 m p unrelated (satisfied completed)

theorem matching_writing_satisfies_canon156 (m : WritingModel)
    (p : OfficeProvision) (w : ProvisionWriting)
    (recorded : m.recorded w) (same : recordsProvision w p) :
    Canon156DutySatisfied m p := by
  intro _
  exact matching_record_fulfills_canon156 m p w recorded same

/-- C.157 gives a default free-conferral competence to a diocesan bishop
for an office in that bishop's own particular church. Bishop identity and
church location must be independently supplied. -/
structure BishopConferralCase where
  provision : OfficeProvision
  church : TerritoryId
  instant : Instant
  diocesanBishopOf : SubjectId → TerritoryId → Instant → Prop
  officeInChurch : OfficeId → TerritoryId → Prop
  explicitContraryLaw : Prop

def Canon157DefaultCompetence (c : BishopConferralCase) : Prop :=
  c.provision.route = .freeConferral ∧
  c.diocesanBishopOf c.provision.authority c.church c.instant ∧
  c.officeInChurch c.provision.office.identity c.church ∧
  ¬ c.explicitContraryLaw

/-- Feed the derived c.157 competence into the existing office provision
model without treating an unrelated supplied authority flag as proof. -/
def provisionWithCanon157Authority (c : BishopConferralCase) : OfficeProvision :=
  { c.provision with authorityCompetent := Canon157DefaultCompetence c }

theorem own_church_bishop_can_freely_confer (c : BishopConferralCase)
    (route : c.provision.route = .freeConferral)
    (bishop : c.diocesanBishopOf c.provision.authority c.church c.instant)
    (located : c.officeInChurch c.provision.office.identity c.church)
    (noException : ¬ c.explicitContraryLaw) :
    Canon157DefaultCompetence c :=
  ⟨route, bishop, located, noException⟩

theorem contrary_law_blocks_canon157_default (c : BishopConferralCase)
    (contrary : c.explicitContraryLaw) :
    ¬ Canon157DefaultCompetence c := by
  intro competent
  exact competent.2.2.2 contrary

theorem outside_particular_church_blocks_canon157_default
    (c : BishopConferralCase)
    (outside : ¬ c.officeInChurch c.provision.office.identity c.church) :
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
    (c : BishopConferralCase) (contrary : c.explicitContraryLaw) :
    ¬ provisionGround (provisionWithCanon157Authority c) := by
  intro ground
  exact contrary_law_blocks_canon157_default c contrary ground.1

theorem missing_writing_is_possible (p : OfficeProvision) :
    ∃ m : WritingModel, ¬ canon156Written m p := by
  exact ⟨⟨fun _ => False⟩, by
    intro h
    rcases h with ⟨_, impossible, _⟩
    exact impossible⟩

/-- The act and officeholding facts are supplied by one factual model.
`responsibleForSelf` is an objective capacity fact, not the negation of a
deeming or the absence of adverse evidence. -/
structure ResignationCase where
  facts : FactualModel
  person : PhysicalPersonId
  office : OfficeId
  act : ActId
  instant : Instant
  holder : facts.officeHeld person office instant
  actor : facts.participant act (.physical person) .actor
  responsibleForSelf : Prop
  justCause : Prop
  graveFear : Prop
  fearUnjustlyInflicted : Prop
  fraud : Prop
  substantialError : Prop
  simony : Prop

/-- C.187 grants this permission; it does not say a resignation without a
just cause is valid or invalid. -/
def PermittedByCanon187 (c : ResignationCase) : Prop :=
  c.responsibleForSelf ∧ c.justCause

theorem capable_holder_with_just_cause_may_resign (c : ResignationCase)
    (capacity : c.responsibleForSelf) (cause : c.justCause) :
    PermittedByCanon187 c := ⟨capacity, cause⟩

/-- The Latin witness separates unjustly induced grave fear, fraud,
substantial error and simony. -/
inductive InvalidByCanon188 (c : ResignationCase) : Prop where
  | unjustFear : c.graveFear → c.fearUnjustlyInflicted → InvalidByCanon188 c
  | fraud : c.fraud → InvalidByCanon188 c
  | substantialError : c.substantialError → InvalidByCanon188 c
  | simony : c.simony → InvalidByCanon188 c

theorem canon188_fear_requires_gravity_and_injustice (c : ResignationCase)
    (gravity : c.graveFear) (injustice : c.fearUnjustlyInflicted) :
    InvalidByCanon188 c := InvalidByCanon188.unjustFear gravity injustice

theorem canon188_invalidity_routes (c : ResignationCase)
    (h : InvalidByCanon188 c) :
    (c.graveFear ∧ c.fearUnjustlyInflicted) ∨ c.fraud ∨
      c.substantialError ∨ c.simony := by
  cases h with
  | unjustFear gravity injustice => exact Or.inl ⟨gravity, injustice⟩
  | fraud fraud => exact Or.inr (Or.inl fraud)
  | substantialError error => exact Or.inr (Or.inr (Or.inl error))
  | simony simony => exact Or.inr (Or.inr (Or.inr simony))

theorem grave_fear_alone_does_not_trigger_canon188 (c : ResignationCase)
    (notUnjust : ¬ c.fearUnjustlyInflicted) (noFraud : ¬ c.fraud)
    (noError : ¬ c.substantialError) (noSimony : ¬ c.simony) :
    ¬ InvalidByCanon188 c := by
  intro h
  rcases canon188_invalidity_routes c h with ⟨_, unjust⟩ | fraud | error | simony
  · exact notUnjust unjust
  · exact noFraud fraud
  · exact noError error
  · exact noSimony simony

theorem canon187_permission_does_not_cancel_canon188 (c : ResignationCase)
    (capacity : c.responsibleForSelf) (cause : c.justCause)
    (fraud : c.fraud) :
    PermittedByCanon187 c ∧ InvalidByCanon188 c :=
  ⟨⟨capacity, cause⟩, InvalidByCanon188.fraud fraud⟩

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
  presenter : Presenter
  nominees : List PhysicalPersonId
  timing : PresentationTiming
  hasRight : Presenter → OfficeId → Prop
  isCollegeOrGroup : InstitutionId → Prop
  isMember : PhysicalPersonId → InstitutionId → Prop

def Canon160SlateAllowed (c : PresentationCase) : Prop :=
  c.hasRight c.presenter c.office ∧ c.nominees ≠ []

def SelfPresentation (c : PresentationCase) : Prop :=
  ∃ p, c.presenter = .physical p ∧ p ∈ c.nominees

def Canon160PresentationAllowed (c : PresentationCase) : Prop :=
  Canon160SlateAllowed c ∧ ¬ SelfPresentation c

theorem canon160_many_candidates_same_right (c : PresentationCase)
    (right : c.hasRight c.presenter c.office)
    (nonempty : c.nominees ≠ []) : Canon160SlateAllowed c :=
  ⟨right, nonempty⟩

theorem canon160_self_presentation_forbidden (c : PresentationCase)
    (self : SelfPresentation c) : ¬ Canon160PresentationAllowed c := by
  intro allowed
  exact allowed.2 self

theorem canon160_physical_holder_cannot_nominate_self
    (c : PresentationCase) (p : PhysicalPersonId)
    (presenter : c.presenter = .physical p) (listed : p ∈ c.nominees) :
    ¬ Canon160PresentationAllowed c :=
  canon160_self_presentation_forbidden c ⟨p, presenter, listed⟩

theorem canon160_college_may_present_member
    (c : PresentationCase) (college : InstitutionId)
    (presenter : c.presenter = .group college)
    (_college : c.isCollegeOrGroup college)
    (_member : ∃ p, p ∈ c.nominees ∧ c.isMember p college)
    (right : c.hasRight c.presenter c.office)
    (nonempty : c.nominees ≠ []) :
    Canon160PresentationAllowed c := by
  refine ⟨⟨right, nonempty⟩, ?_⟩
  intro self
  rcases self with ⟨p, physical, _⟩
  rw [presenter] at physical
  cases physical

theorem canon160_timing_independent (c : PresentationCase)
    (right : c.hasRight c.presenter c.office)
    (nonempty : c.nominees ≠ []) :
    Canon160SlateAllowed { c with timing := .simultaneous } ∧
    Canon160SlateAllowed { c with timing := .successive } :=
  ⟨⟨right, nonempty⟩, ⟨right, nonempty⟩⟩

/-- C.194 removes an officeholder by law for one of three distinct factual
routes. A declaration for the latter routes is a separate institutional act. -/
inductive RemovalRoute where
  | clericalLoss | publicDefection | marriageAttempt
  deriving DecidableEq, Repr

structure RemovalCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  office : OfficeId
  heldTime : Instant
  assessmentTime : Instant
  heldOffice : facts.facts.officeHeld person office heldTime
  timeOrder : heldTime.tick ≤ assessmentTime.tick
  publiclyDefectedFromFaith : PhysicalPersonId → Instant → Prop
  publiclyDefectedFromCommunion : PhysicalPersonId → Instant → Prop
  attemptedMarriage : PhysicalPersonId → EventId → Prop
  civilOnlyAttempt : EventId → Prop

def RemovalGround (c : RemovalCase) : RemovalRoute → Prop
  | .clericalLoss =>
      ∃ earlier lossTime, earlier.tick < lossTime.tick ∧
        lossTime.tick ≤ c.assessmentTime.tick ∧
        c.facts.facts.hasStatus c.person .cleric earlier ∧
        ¬ c.facts.facts.hasStatus c.person .cleric lossTime
  | .publicDefection =>
      ∃ eventTime, eventTime.tick ≤ c.assessmentTime.tick ∧
        (c.publiclyDefectedFromFaith c.person eventTime ∨
          c.publiclyDefectedFromCommunion c.person eventTime)
  | .marriageAttempt =>
      ∃ event eventTime, c.attemptedMarriage c.person event ∧
        c.facts.facts.hasStatus c.person .cleric eventTime ∧
        c.facts.facts.eventOccurred event eventTime ∧
        eventTime.tick ≤ c.assessmentTime.tick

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
    (beforeAssessment : eventTime.tick ≤ c.assessmentTime.tick) :
    RemovedByCanon194 c :=
  attempted_marriage_removes_by_law c
    ⟨event, eventTime, attempted, cleric, occurred, beforeAssessment⟩

structure RemovalDeclaration where
  subject : PhysicalPersonId
  office : OfficeId
  route : RemovalRoute
  issuer : SubjectId
  act : ActId

structure DeclarationModel where
  established : RemovalDeclaration → Prop
  competentFor : SubjectId → OfficeId → Prop

def HasCompetentDeclaration (m : DeclarationModel) (c : RemovalCase)
    (route : RemovalRoute) : Prop :=
  ∃ declaration, m.established declaration ∧
    declaration.subject = c.person ∧ declaration.office = c.office ∧
    declaration.route = route ∧
    m.competentFor declaration.issuer c.office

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
    (established : m.established d) (subject : d.subject = c.person)
    (office : d.office = c.office) (sameRoute : d.route = route)
    (competent : m.competentFor d.issuer c.office) :
    EnforceableUnderCanon194 m c route :=
  ⟨ground, Or.inr ⟨d, established, subject, office, sameRoute, competent⟩⟩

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
  let m : DeclarationModel := ⟨fun _ => False, fun _ _ => False⟩
  refine ⟨m, public_defection_removes_by_law c ground, ?_⟩
  intro enforceable
  obtain ⟨declaration, established, _⟩ :=
    public_defection_enforcement_needs_declaration m c enforceable
  exact established

end CanonLaw.Stage4.SimpleOfficeNorms
