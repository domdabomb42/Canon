import CanonLaw.Core.Coherence
import CanonLaw.Sources.Identity

/-! Local witness scope: CIC 1983 cc.119, 124–128. The predicates below
are classified case premises. They do not determine source applicability. -/
namespace CanonLaw.Stage4.CollegialAndJuridicActs

open CanonLaw.Ontology

def absoluteMajority (yes total : Nat) : Prop := total < 2 * yes
def quorum (present convoked : Nat) : Prop := convoked < 2 * present

structure Ballot where
  convoked : Nat
  present : Nat
  yes : Nat
  bounded : yes ≤ present ∧ present ≤ convoked

def ordinaryApprovalGround (b : Ballot) : Prop :=
  quorum b.present b.convoked ∧ absoluteMajority b.yes b.present

theorem exactly_half_fails_majority (n : Nat) :
    ¬ absoluteMajority n (2 * n) := by simp [absoluteMajority]

theorem approval_requires_quorum (b : Ballot)
    (h : ordinaryApprovalGround b) : quorum b.present b.convoked := h.1

/-- C.119 n.3 concerns a collegial act touching all members as individuals.
Applicable contrary law/statute and its satisfaction are separate. -/
structure IndividuallyAffectedAct where
  act : ActId
  college : InstitutionId
  isCollegialAct : InstitutionId → ActId → Prop
  member : SubjectId → Prop
  membershipSurveyComplete : Prop
  affected : SubjectId → ActId → Prop
  approves : SubjectId → ActId → Prop
  contrarySurveyComplete : Prop
  applicableLawOrStatute : WitnessId → InstitutionId → ActId → Prop
  changesIndividualApprovalRule : WitnessId → InstitutionId → ActId → Prop
  precedenceResolvedFor : WitnessId → ActId → Prop
  overrideApprovalSatisfied : WitnessId → ActId → Prop

def IndividualApprovalOverride (c : IndividuallyAffectedAct) (witness : WitnessId) : Prop :=
  c.applicableLawOrStatute witness c.college c.act ∧
  c.changesIndividualApprovalRule witness c.college c.act

def AllMembersIndividuallyAffected (c : IndividuallyAffectedAct) : Prop :=
  c.isCollegialAct c.college c.act ∧ c.membershipSurveyComplete ∧
  (∃ p, c.member p) ∧ (∀ p, c.member p → c.affected p c.act)

def UnanimityDutyByCanon119n3 (c : IndividuallyAffectedAct) : Prop :=
  AllMembersIndividuallyAffected c ∧ c.contrarySurveyComplete ∧
    ¬ ∃ witness, IndividualApprovalOverride c witness

def allAffectedApprove (c : IndividuallyAffectedAct) : Prop :=
  ∀ p, c.member p → c.approves p c.act

/-- Compliance with the applicable approval rule is not the existence
of the duty itself, and does not establish validity of the entire act. -/
def Canon119IndividualApproval (c : IndividuallyAffectedAct) : Prop :=
  (UnanimityDutyByCanon119n3 c ∧ allAffectedApprove c) ∨
  (AllMembersIndividuallyAffected c ∧ c.contrarySurveyComplete ∧
    ∃ witness, IndividualApprovalOverride c witness ∧
      c.precedenceResolvedFor witness c.act ∧ c.overrideApprovalSatisfied witness c.act)

theorem canon119_default_requires_each_affected_subject
    (c : IndividuallyAffectedAct) (default : UnanimityDutyByCanon119n3 c)
    (approved : Canon119IndividualApproval c) (p : SubjectId)
    (member : c.member p) : c.approves p c.act := by
  rcases approved with ⟨_, unanimity⟩ | ⟨_, _, w, applicable, _, _⟩
  · exact unanimity p member
  · exact False.elim (default.2.2 ⟨w, applicable⟩)

theorem canon119_one_dissenter_blocks_default
    (c : IndividuallyAffectedAct) (default : UnanimityDutyByCanon119n3 c)
    (p : SubjectId) (member : c.member p)
    (dissents : ¬ c.approves p c.act) :
    ¬ Canon119IndividualApproval c := by
  intro approved
  exact dissents (canon119_default_requires_each_affected_subject
    c default approved p member)

theorem canon119_unanimity_suffices_by_default
    (c : IndividuallyAffectedAct) (default : UnanimityDutyByCanon119n3 c)
    (unanimous : allAffectedApprove c) : Canon119IndividualApproval c :=
  Or.inl ⟨default, unanimous⟩

theorem canon119_identified_override_controls
    (c : IndividuallyAffectedAct) (w : WitnessId)
    (allAffected : AllMembersIndividuallyAffected c)
    (review : c.contrarySurveyComplete)
    (applicable : IndividualApprovalOverride c w)
    (resolved : c.precedenceResolvedFor w c.act)
    (satisfied : c.overrideApprovalSatisfied w c.act) :
    Canon119IndividualApproval c :=
  Or.inr ⟨allAffected, review, w, applicable, resolved, satisfied⟩

/-- An act is tied to the supplied model and its occurrence. Qualification,
essentials and law-required form are independent positive premises. -/
structure ActCase where
  model : CoherentFacts
  act : Act
  event : Event
  actor : SubjectId
  eventLink : act.event = event.id
  coherentAct : actCoherent model act
  coherentEvent : eventCoherent model event
  participation : model.facts.participant act.id actor .actor
  actorQualifiedFor : SubjectId → ActId → Instant → Prop
  essentialElement : ActId → String → Prop
  essentialElementPresent : ActId → String → Prop
  essentialSurveyComplete : Prop
  imposedForValidity : WitnessId → ActId → String → Prop
  applicableValiditySource : WitnessId → ActId → Instant → Prop
  requirementPresent : ActId → String → Prop
  validityRequirementSurveyComplete : Prop
  externalElement : ActId → String → Prop
  externallyRegularElement : ActId → String → Prop
  externalElementsSurveyComplete : Prop
  presumptionRebutted : ActId → Prop

def ActCase.qualified (c : ActCase) : Prop :=
  c.actorQualifiedFor c.actor c.act.id c.event.occurredAt

def ActCase.essentialsPresent (c : ActCase) : Prop :=
  ∀ element, c.essentialElement c.act.id element → c.essentialElementPresent c.act.id element

def ActCase.requiredFormPresent (c : ActCase) : Prop :=
  ∀ witness requirement,
    c.applicableValiditySource witness c.act.id c.event.occurredAt →
    c.imposedForValidity witness c.act.id requirement → c.requirementPresent c.act.id requirement

def validityGround (c : ActCase) : Prop :=
  c.qualified ∧ c.essentialsPresent ∧ c.requiredFormPresent ∧
    c.essentialSurveyComplete ∧ c.validityRequirementSurveyComplete

/-- C.124 §1 states necessary conditions. An absence yields this local
invalidity route; their presence alone does not establish full validity. -/
inductive InvalidByCanon124 (c : ActCase) : Prop where
  | unqualified : ¬ c.qualified → InvalidByCanon124 c
  | missingEssentials : ¬ c.essentialsPresent → InvalidByCanon124 c
  | missingValidForm : ¬ c.requiredFormPresent → InvalidByCanon124 c

theorem canon124_missing_qualification_invalid (c : ActCase)
    (notQualified : ¬ c.qualified) : InvalidByCanon124 c :=
  InvalidByCanon124.unqualified notQualified

theorem canon124_missing_essentials_invalid (c : ActCase)
    (missing : ¬ c.essentialsPresent) : InvalidByCanon124 c :=
  InvalidByCanon124.missingEssentials missing

theorem canon124_missing_required_form_invalid (c : ActCase)
    (missing : ¬ c.requiredFormPresent) : InvalidByCanon124 c :=
  InvalidByCanon124.missingValidForm missing

theorem canon124_grounds_exclude_local_invalidity (c : ActCase)
    (grounds : validityGround c) : ¬ InvalidByCanon124 c := by
  intro invalid
  cases invalid with
  | unqualified h => exact h grounds.1
  | missingEssentials h => exact h grounds.2.1
  | missingValidForm h => exact h grounds.2.2.1

theorem missing_form_blocks_ground (c : ActCase)
    (missing : ¬ c.requiredFormPresent) : ¬ validityGround c := by
  intro h
  exact missing h.2.2.1

/-- C.124 §2 external correctness is distinct from essential elements and
objective validity. -/
def externalRegularity (c : ActCase) : Prop :=
  c.externalElementsSurveyComplete ∧
  ∀ element, c.externalElement c.act.id element → c.externallyRegularElement c.act.id element

inductive PresumedValidByCanon124 (c : ActCase) : Prop where
  | external : externalRegularity c → PresumedValidByCanon124 c

/-- The prima facie presumption may be rebutted by established evidence.
A later rebuttal does not erase the external regularity that triggered it. -/
def UnrebuttedPresumptionByCanon124 (c : ActCase) : Prop :=
  PresumedValidByCanon124 c ∧ ¬ c.presumptionRebutted c.act.id

theorem canon124_external_correctness_presumes_validity (c : ActCase)
    (regular : externalRegularity c) : PresumedValidByCanon124 c :=
  PresumedValidByCanon124.external regular

theorem canon124_presumption_can_coexist_with_local_invalidity (c : ActCase)
    (regular : externalRegularity c) (notQualified : ¬ c.qualified) :
    PresumedValidByCanon124 c ∧ InvalidByCanon124 c :=
  ⟨PresumedValidByCanon124.external regular,
    InvalidByCanon124.unqualified notQualified⟩

theorem regularity_does_not_imply_qualification :
    ∃ q e f : Prop, (e ∧ f) ∧ ¬ (q ∧ e ∧ f) := by
  exact ⟨False, True, True, ⟨trivial, trivial⟩, by simp⟩

def irresistibleExternalForce (external irresistible : Prop) : Prop :=
  external ∧ irresistible
def fearRescissionGround (grave unjust judgeSentence : Prop) : Prop :=
  grave ∧ unjust ∧ judgeSentence
def substantialError (aboutSubstance sineQuaNon : Prop) : Prop :=
  aboutSubstance ∨ sineQuaNon

theorem force_and_fear_are_distinct :
    ∃ external irresistible grave unjust : Prop,
      irresistibleExternalForce external irresistible ∧
      ¬ (grave ∧ unjust) := by
  exact ⟨True, True, False, False, ⟨trivial, trivial⟩, by simp⟩

/-- C.125 §1 creates a legal deeming from an externally inflicted,
irresistible force that caused this identified act. The objective event in
the coherent factual model is not erased. -/
structure ForcedActCase where
  actCase : ActCase
  person : PhysicalPersonId
  placesActForActor : PhysicalPersonId → SubjectId → ActId → Prop
  actualPerformer : placesActForActor person actCase.actor actCase.act.id
  forceEvent : Event
  forceOccurred : eventCoherent actCase.model forceEvent
  forceBeforeOrDuringAct : forceEvent.occurredAt.tick ≤ actCase.event.occurredAt.tick
  forceInflictedExternally : EventId → PhysicalPersonId → Prop
  unableToResistForce : PhysicalPersonId → EventId → Prop
  causedActByForce : EventId → PhysicalPersonId → ActId → Prop

def ForcedActCase.externalForce (c : ForcedActCase) : Prop :=
  c.forceInflictedExternally c.forceEvent.id c.person

def ForcedActCase.couldNotResist (c : ForcedActCase) : Prop :=
  c.unableToResistForce c.person c.forceEvent.id

def ForcedActCase.forceCausedAct (c : ForcedActCase) : Prop :=
  c.causedActByForce c.forceEvent.id c.person c.actCase.act.id

inductive DeemedNeverPlacedByCanon125 (c : ForcedActCase) : Prop where
  | irresistibleForce : c.externalForce → c.couldNotResist →
      c.forceCausedAct → DeemedNeverPlacedByCanon125 c

theorem externally_forced_irresistible_act_deemed_never_placed
    (c : ForcedActCase) (external : c.externalForce)
    (irresistible : c.couldNotResist) (caused : c.forceCausedAct) :
    DeemedNeverPlacedByCanon125 c :=
  DeemedNeverPlacedByCanon125.irresistibleForce external irresistible caused

theorem resistance_blocks_this_canon125_route (c : ForcedActCase)
    (resistible : ¬ c.couldNotResist) :
    ¬ DeemedNeverPlacedByCanon125 c := by
  intro deemed
  cases deemed with
  | irresistibleForce _ irresistible _ => exact resistible irresistible

theorem unrelated_force_does_not_trigger_canon125 (c : ForcedActCase)
    (unrelated : ¬ c.forceCausedAct) :
    ¬ DeemedNeverPlacedByCanon125 c := by
  intro deemed
  cases deemed with
  | irresistibleForce _ _ caused => exact unrelated caused

theorem legal_deeming_preserves_objective_event_record (c : ForcedActCase)
    (_deemed : DeemedNeverPlacedByCanon125 c) :
    c.actCase.model.facts.eventOccurred
      c.actCase.event.id c.actCase.event.occurredAt :=
  c.actCase.coherentEvent

/-- C.125 §2 treats unjustly inflicted grave fear and fraud as separate
causes. A contrary law may invalidate, while rescission needs an identified
judicial sentence and an authorized route to the judge. -/
structure RescissionSentence where
  act : Act
  event : Event
  eventLink : act.event = event.id
  judge : SubjectId
  target : ActId
  petitioner : Option SubjectId
  exOfficio : Prop

structure FearFraudCase where
  actCase : ActCase
  injured : SubjectId
  injuredByAct : SubjectId → ActId → Prop
  person : PhysicalPersonId
  performsFor : PhysicalPersonId → SubjectId → ActId → Prop
  actualPerformer : performsFor person actCase.actor actCase.act.id
  graveFearInflicted : EventId → PhysicalPersonId → Prop
  fearUnjustlyInflicted : EventId → PhysicalPersonId → Prop
  deceit : EventId → PhysicalPersonId → Prop
  fearCausesAct : EventId → PhysicalPersonId → ActId → Prop
  deceitCausesAct : EventId → PhysicalPersonId → ActId → Prop
  otherLaw : Option WitnessId
  otherLawInvalidates : WitnessId → ActId → Prop
  otherLawApplies : WitnessId → ActId → Instant → Prop
  otherLawSurveyComplete : Prop
  successorInLaw : SubjectId → SubjectId → ActId → Instant → Prop
  injuredPartyPetition : SubjectId → ActId → ActId → Prop
  officialProceeding : SubjectId → ActId → ActId → Prop
  sentenceEstablished : RescissionSentence → Prop
  competentJudge : SubjectId → ActId → Instant → Prop

def GraveUnjustFearCausesAct (c : FearFraudCase) : Prop :=
  ∃ event time, c.actCase.model.facts.eventOccurred event time ∧
    time.tick ≤ c.actCase.event.occurredAt.tick ∧
    c.graveFearInflicted event c.person ∧ c.fearUnjustlyInflicted event c.person ∧
    c.fearCausesAct event c.person c.actCase.act.id

def DeceitCausesAct (c : FearFraudCase) : Prop :=
  ∃ event time, c.actCase.model.facts.eventOccurred event time ∧
    time.tick ≤ c.actCase.event.occurredAt.tick ∧
    c.deceit event c.person ∧ c.deceitCausesAct event c.person c.actCase.act.id

def Canon125FearOrFraud (c : FearFraudCase) : Prop :=
  GraveUnjustFearCausesAct c ∨ DeceitCausesAct c

def OtherLaw125Invalidates (c : FearFraudCase) : Prop :=
  ∃ witness, c.otherLawApplies witness c.actCase.act.id c.actCase.event.occurredAt ∧
    c.otherLawInvalidates witness c.actCase.act.id

def ValidAsToCanon125FearFraud (c : FearFraudCase) : Prop :=
  Canon125FearOrFraud c ∧ c.otherLawSurveyComplete ∧ ¬ OtherLaw125Invalidates c

/-- The clause supplies a ground for judicial rescission. Actual rescission
requires a competent, coherent sentence and an authorized proceeding. -/
def EligibleForJudicialRescissionByCanon125 (c : FearFraudCase) : Prop :=
  ValidAsToCanon125FearFraud c

def Canon125Standing (c : FearFraudCase) (s : RescissionSentence) : Prop :=
  (s.exOfficio ∧ c.officialProceeding s.judge s.act.id s.target) ∨
  (s.petitioner = some c.injured ∧ c.injuredByAct c.injured s.target ∧
    c.injuredPartyPetition c.injured s.target s.act.id) ∨
    ∃ successor, s.petitioner = some successor ∧ c.injuredByAct c.injured s.target ∧
      c.successorInLaw successor c.injured s.target s.event.occurredAt ∧
      c.injuredPartyPetition successor s.target s.act.id

def JudicialRescissionSentenceByCanon125 (c : FearFraudCase) (s : RescissionSentence) : Prop :=
  c.sentenceEstablished s ∧ actCoherent c.actCase.model s.act ∧
    eventCoherent c.actCase.model s.event ∧
    c.actCase.model.facts.participant s.act.id s.judge .actor ∧
    c.competentJudge s.judge c.actCase.act.id s.event.occurredAt ∧
    c.actCase.event.occurredAt.tick ≤ s.event.occurredAt.tick ∧
    s.target = c.actCase.act.id ∧ Canon125Standing c s

def RescindedByCanon125 (c : FearFraudCase) : Prop :=
  EligibleForJudicialRescissionByCanon125 c ∧
  ∃ sentence, JudicialRescissionSentenceByCanon125 c sentence

theorem unjust_grave_fear_with_no_other_law_valid_as_to_125
    (c : FearFraudCase) (ground : GraveUnjustFearCausesAct c)
    (survey : c.otherLawSurveyComplete)
    (noOtherLaw : ¬ OtherLaw125Invalidates c) :
    ValidAsToCanon125FearFraud c :=
  ⟨Or.inl ground, survey, noOtherLaw⟩

theorem fraud_with_no_other_law_valid_as_to_125
    (c : FearFraudCase) (ground : DeceitCausesAct c)
    (survey : c.otherLawSurveyComplete)
    (noOtherLaw : ¬ OtherLaw125Invalidates c) :
    ValidAsToCanon125FearFraud c :=
  ⟨Or.inr ground, survey, noOtherLaw⟩

theorem no_judicial_sentence_no_canon125_rescission (c : FearFraudCase)
    (none : ∀ sentence, ¬ c.sentenceEstablished sentence) :
    ¬ RescindedByCanon125 c := by
  intro rescinded
  rcases rescinded.2 with ⟨sentence, grounds⟩
  exact none sentence grounds.1

theorem competent_official_sentence_rescinds_under_canon125
    (c : FearFraudCase) (eligible : EligibleForJudicialRescissionByCanon125 c)
    (sentence : RescissionSentence)
    (actual : JudicialRescissionSentenceByCanon125 c sentence)
    (_official : sentence.exOfficio) :
    RescindedByCanon125 c :=
  ⟨eligible, sentence, actual⟩

theorem c125_rescission_does_not_erase_initial_validity_route
    (c : FearFraudCase) (valid : ValidAsToCanon125FearFraud c)
    (sentence : RescissionSentence)
    (actual : JudicialRescissionSentenceByCanon125 c sentence) :
    ValidAsToCanon125FearFraud c ∧ RescindedByCanon125 c :=
  ⟨valid, valid, sentence, actual⟩

theorem nonsubstantial_error_not_substantial (a b : Prop)
    (ha : ¬ a) (hb : ¬ b) : ¬ substantialError a b := by
  intro h
  cases h with
  | inl h => exact ha h
  | inr h => exact hb h

/-- C.126 assesses the error that gave rise to this act. An overriding
law and a possible rescissory action are identified by separate witnesses. -/
structure ErrorActCase where
  actCase : ActCase
  person : PhysicalPersonId
  performsFor : PhysicalPersonId → SubjectId → ActId → Prop
  actualPerformer : performsFor person actCase.actor actCase.act.id
  ignoranceCausedAct : WitnessId → PhysicalPersonId → ActId → Prop
  errorCausedAct : WitnessId → PhysicalPersonId → ActId → Prop
  concernsSubstance : WitnessId → ActId → Prop
  sineQuaNonCondition : WitnessId → ActId → Prop
  causeSurveyComplete : Prop
  otherLaw : Option WitnessId
  otherLawApplies : WitnessId → ActId → Instant → Prop
  otherLawInvalidates : WitnessId → ActId → Prop
  otherLawSurveyComplete : Prop
  rescissionLaw : Option WitnessId
  rescissionLawApplies : WitnessId → ActId → Prop
  rescissionPermitted : WitnessId → ActId → Prop

def CausedByErrorOrIgnorance (c : ErrorActCase) (cause : WitnessId) : Prop :=
  c.ignoranceCausedAct cause c.person c.actCase.act.id ∨
    c.errorCausedAct cause c.person c.actCase.act.id

def HasErrorOrIgnorance (c : ErrorActCase) : Prop :=
  ∃ cause, CausedByErrorOrIgnorance c cause

def OtherLaw126Invalidates (c : ErrorActCase) : Prop :=
  ∃ witness, c.otherLawApplies witness c.actCase.act.id c.actCase.event.occurredAt ∧
    c.otherLawInvalidates witness c.actCase.act.id

def SubstantialCauseByCanon126 (c : ErrorActCase) (cause : WitnessId) : Prop :=
  c.concernsSubstance cause c.actCase.act.id ∨ c.sineQuaNonCondition cause c.actCase.act.id

def InvalidByCanon126 (c : ErrorActCase) : Prop :=
  ∃ cause, CausedByErrorOrIgnorance c cause ∧ SubstantialCauseByCanon126 c cause

/-- The default validity statement is local to c.126's error criterion.
It does not override invalidity from other canons or c.124 prerequisites. -/
def ValidAsToCanon126 (c : ErrorActCase) : Prop :=
  HasErrorOrIgnorance c ∧ c.causeSurveyComplete ∧
    ¬ InvalidByCanon126 c ∧ c.otherLawSurveyComplete ∧ ¬ OtherLaw126Invalidates c

def RescissoryActionPossibleBy126 (c : ErrorActCase) : Prop :=
  HasErrorOrIgnorance c ∧
  ∃ witness, c.rescissionLawApplies witness c.actCase.act.id ∧
    c.rescissionPermitted witness c.actCase.act.id

theorem substantial_error_invalidates_under_canon126 (c : ErrorActCase)
    (cause : WitnessId) (arose : CausedByErrorOrIgnorance c cause)
    (substantial : SubstantialCauseByCanon126 c cause) :
    InvalidByCanon126 c := ⟨cause, arose, substantial⟩

theorem nonessential_error_valid_as_to_canon126 (c : ErrorActCase)
    (arose : HasErrorOrIgnorance c) (survey : c.causeSurveyComplete)
    (nonessential : ∀ cause, CausedByErrorOrIgnorance c cause → ¬ SubstantialCauseByCanon126 c cause)
    (lawSurvey : c.otherLawSurveyComplete)
    (noOtherLaw : ¬ OtherLaw126Invalidates c) :
    ValidAsToCanon126 c :=
  ⟨arose, survey, (fun ⟨cause, caused, substantial⟩ => nonessential cause caused substantial),
    lawSurvey, noOtherLaw⟩

theorem invalid_and_default_valid_disjoint (c : ErrorActCase) :
    ¬ (InvalidByCanon126 c ∧ ValidAsToCanon126 c) :=
  fun both => both.2.2.2.1 both.1

theorem identified_other_law_blocks_canon126_default (c : ErrorActCase)
    (witness : WitnessId)
    (applicable : c.otherLawApplies witness c.actCase.act.id c.actCase.event.occurredAt)
    (invalidates : c.otherLawInvalidates witness c.actCase.act.id) :
    ¬ ValidAsToCanon126 c :=
  fun valid => valid.2.2.2.2 ⟨witness, applicable, invalidates⟩

theorem rescissory_action_can_coexist_with_default_validity (c : ErrorActCase)
    (valid : ValidAsToCanon126 c) (witness : WitnessId)
    (applies : c.rescissionLawApplies witness c.actCase.act.id)
    (permitted : c.rescissionPermitted witness c.actCase.act.id) :
    ValidAsToCanon126 c ∧ RescissoryActionPossibleBy126 c :=
  ⟨valid, valid.1, witness, applies, permitted⟩

/-- Earlier overrestrictive fragment retained for compatibility. It does
not cover the juridic-act route of c.128 and must not be used as the complete
reparation rule; use `ReparationDutyByCanon128` below. -/
def repairGround (illegitimate damage malice negligence : Prop) : Prop :=
  illegitimate ∧ damage ∧ (malice ∨ negligence)

theorem damage_alone_not_repair : ¬ repairGround False True False False := by
  simp [repairGround]

/-- C.128 distinguishes an illegitimate juridic act from any other
act placed with dolus or culpa. The exact reach of fault conditions to
juridic acts is disputed. Both source readings are explicit. -/
inductive DamageActKind where | juridic | other deriving DecidableEq, Repr
inductive JuridicReparationReading where
  | unlawfulActSufficient
  | faultRequired
  deriving DecidableEq

structure DamageCase where
  model : CoherentFacts
  act : Act
  event : Event
  eventLink : act.event = event.id
  coherentAct : actCoherent model act
  coherentEvent : eventCoherent model event
  actor : SubjectId
  victim : SubjectId
  otherPerson : actor ≠ victim
  actorParticipated : model.facts.participant act.id actor .actor
  kind : DamageActKind
  reading : JuridicReparationReading
  damage : String
  damageCausedBy : ActId → SubjectId → SubjectId → String → Prop
  illegitimateAct : ActId → SubjectId → Prop
  dolus : ActId → SubjectId → Prop
  culpa : ActId → SubjectId → Prop
  repairsDamage : SubjectId → SubjectId → String → Prop

def DamageCase.damageInflictedBy (c : DamageCase) (act : ActId) (victim : SubjectId) : Prop :=
  c.damageCausedBy act c.actor victim c.damage

def DamageCase.illegitimate (c : DamageCase) : Prop := c.illegitimateAct c.act.id c.actor
def DamageCase.fraud (c : DamageCase) : Prop := c.dolus c.act.id c.actor
def DamageCase.negligence (c : DamageCase) : Prop := c.culpa c.act.id c.actor

inductive ReparationDutyByCanon128 (c : DamageCase) : Prop where
  | juridic : c.kind = .juridic → c.illegitimate →
      (c.reading = .unlawfulActSufficient ∨ c.fraud ∨ c.negligence) →
      c.damageInflictedBy c.act.id c.victim → ReparationDutyByCanon128 c
  | otherFraud : c.kind = .other → c.illegitimate → c.fraud →
      c.damageInflictedBy c.act.id c.victim → ReparationDutyByCanon128 c
  | otherNegligence : c.kind = .other → c.illegitimate → c.negligence →
      c.damageInflictedBy c.act.id c.victim → ReparationDutyByCanon128 c

def ReparationDutySatisfiedByCanon128 (c : DamageCase) : Prop :=
  ReparationDutyByCanon128 c ∧ c.repairsDamage c.actor c.victim c.damage

theorem juridic_damage_requires_reparation_without_fault_premise
    (c : DamageCase) (juridic : c.kind = .juridic)
    (unlawful : c.illegitimate)
    (reading : c.reading = .unlawfulActSufficient)
    (damage : c.damageInflictedBy c.act.id c.victim) :
    ReparationDutyByCanon128 c :=
  .juridic juridic unlawful (Or.inl reading) damage

theorem juridic_damage_requires_reparation_with_fault
    (c : DamageCase) (juridic : c.kind = .juridic)
    (unlawful : c.illegitimate) (fault : c.fraud ∨ c.negligence)
    (damage : c.damageInflictedBy c.act.id c.victim) :
    ReparationDutyByCanon128 c :=
  .juridic juridic unlawful (Or.inr fault) damage

theorem negligent_other_act_requires_reparation (c : DamageCase)
    (other : c.kind = .other) (unlawful : c.illegitimate)
    (fault : c.negligence) (damage : c.damageInflictedBy c.act.id c.victim) :
    ReparationDutyByCanon128 c :=
  ReparationDutyByCanon128.otherNegligence other unlawful fault damage

theorem repair_duty_requires_this_act_to_cause_damage (c : DamageCase)
    (duty : ReparationDutyByCanon128 c) :
    c.damageInflictedBy c.act.id c.victim := by
  cases duty with
  | juridic _ _ _ damage => exact damage
  | otherFraud _ _ _ damage => exact damage
  | otherNegligence _ _ _ damage => exact damage

theorem other_act_without_fraud_or_fault_no_canon128_duty (c : DamageCase)
    (other : c.kind = .other) (noFraud : ¬ c.fraud)
    (noFault : ¬ c.negligence) : ¬ ReparationDutyByCanon128 c := by
  intro duty
  cases duty with
  | juridic juridic _ _ _ => rw [other] at juridic; cases juridic
  | otherFraud _ _ fraud _ => exact noFraud fraud
  | otherNegligence _ _ fault _ => exact noFault fault

theorem damage_without_illegitimacy_no_canon128_duty (c : DamageCase)
    (legitimate : ¬ c.illegitimate) : ¬ ReparationDutyByCanon128 c := by
  intro duty
  cases duty with
  | juridic _ unlawful _ _ => exact legitimate unlawful
  | otherFraud _ unlawful _ _ => exact legitimate unlawful
  | otherNegligence _ unlawful _ _ => exact legitimate unlawful

end CanonLaw.Stage4.CollegialAndJuridicActs
