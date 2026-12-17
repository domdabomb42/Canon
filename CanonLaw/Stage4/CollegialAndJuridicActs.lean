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

/-- C.119, n.3 concerns each affected subject as an individual. A contrary
law or statute is an identified source with an explicitly supplied rule. -/
structure IndividualApprovalOverride where
  witness : WitnessId
  approvesAct : ActId → Prop

structure IndividuallyAffectedAct where
  act : ActId
  affected : SubjectId → Prop
  approves : SubjectId → Prop
  override : Option IndividualApprovalOverride

def allAffectedApprove (c : IndividuallyAffectedAct) : Prop :=
  ∀ p, c.affected p → c.approves p

def Canon119IndividualApproval (c : IndividuallyAffectedAct) : Prop :=
  match c.override with
  | none => allAffectedApprove c
  | some source => source.approvesAct c.act

theorem canon119_default_requires_each_affected_subject
    (c : IndividuallyAffectedAct) (default : c.override = none)
    (approved : Canon119IndividualApproval c) (p : SubjectId)
    (affected : c.affected p) : c.approves p := by
  simpa [Canon119IndividualApproval, default, allAffectedApprove] using
    (show allAffectedApprove c from by
      simpa [Canon119IndividualApproval, default] using approved) p affected

theorem canon119_one_dissenter_blocks_default
    (c : IndividuallyAffectedAct) (default : c.override = none)
    (p : SubjectId) (affected : c.affected p)
    (dissents : ¬ c.approves p) :
    ¬ Canon119IndividualApproval c := by
  intro approved
  exact dissents (canon119_default_requires_each_affected_subject
    c default approved p affected)

theorem canon119_unanimity_suffices_by_default
    (c : IndividuallyAffectedAct) (default : c.override = none)
    (unanimous : allAffectedApprove c) : Canon119IndividualApproval c := by
  simpa [Canon119IndividualApproval, default] using unanimous

theorem canon119_identified_override_controls
    (c : IndividuallyAffectedAct) (source : IndividualApprovalOverride)
    (override : c.override = some source) :
    Canon119IndividualApproval c ↔ source.approvesAct c.act := by
  simp [Canon119IndividualApproval, override]

/-- An act is tied to the supplied model and its occurrence. Qualification,
essentials and law-required form are independent positive premises. -/
structure ActCase where
  model : CoherentFacts
  act : Act
  event : Event
  actor : PhysicalPersonId
  eventLink : act.event = event.id
  coherentAct : actCoherent model act
  coherentEvent : eventCoherent model event
  participation : model.facts.participant act.id (.physical actor) .actor
  qualified : Prop
  essentialsPresent : Prop
  requiredFormPresent : Prop
  externallyCorrect : Prop

def validityGround (c : ActCase) : Prop :=
  c.qualified ∧ c.essentialsPresent ∧ c.requiredFormPresent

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
  | missingValidForm h => exact h grounds.2.2

theorem missing_form_blocks_ground (c : ActCase)
    (missing : ¬ c.requiredFormPresent) : ¬ validityGround c := by
  intro h
  exact missing h.2.2

/-- C.124 §2 external correctness is distinct from essential elements and
objective validity. -/
def externalRegularity (c : ActCase) : Prop :=
  c.externallyCorrect

inductive PresumedValidByCanon124 (c : ActCase) : Prop where
  | external : externalRegularity c → PresumedValidByCanon124 c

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
  externalForce : Prop
  couldNotResist : Prop
  forceCausedAct : Prop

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
  act : ActId
  judge : SubjectId
  target : ActId
  petitioner : Option SubjectId
  exOfficio : Prop

structure FearFraudCase where
  actCase : ActCase
  injured : SubjectId
  graveFear : Prop
  fearUnjustlyInflicted : Prop
  fraud : Prop
  causedAct : Prop
  otherLaw : Option WitnessId
  otherLawInvalidates : WitnessId → ActId → Prop
  successorOf : SubjectId → SubjectId → Prop
  sentenceEstablished : RescissionSentence → Prop
  competentJudge : SubjectId → Prop

def Canon125FearOrFraud (c : FearFraudCase) : Prop :=
  c.causedAct ∧
    ((c.graveFear ∧ c.fearUnjustlyInflicted) ∨ c.fraud)

def OtherLaw125Invalidates (c : FearFraudCase) : Prop :=
  ∃ witness, c.otherLaw = some witness ∧
    c.otherLawInvalidates witness c.actCase.act.id

def ValidAsToCanon125FearFraud (c : FearFraudCase) : Prop :=
  Canon125FearOrFraud c ∧ ¬ OtherLaw125Invalidates c

def Canon125Standing (c : FearFraudCase) (s : RescissionSentence) : Prop :=
  s.exOfficio ∨ s.petitioner = some c.injured ∨
    ∃ successor, s.petitioner = some successor ∧ c.successorOf successor c.injured

def RescindedByCanon125 (c : FearFraudCase) : Prop :=
  Canon125FearOrFraud c ∧
  ∃ sentence, c.sentenceEstablished sentence ∧
    c.competentJudge sentence.judge ∧
    sentence.target = c.actCase.act.id ∧
    Canon125Standing c sentence

theorem unjust_grave_fear_with_no_other_law_valid_as_to_125
    (c : FearFraudCase) (caused : c.causedAct)
    (grave : c.graveFear) (unjust : c.fearUnjustlyInflicted)
    (noOtherLaw : ¬ OtherLaw125Invalidates c) :
    ValidAsToCanon125FearFraud c :=
  ⟨⟨caused, Or.inl ⟨grave, unjust⟩⟩, noOtherLaw⟩

theorem fraud_with_no_other_law_valid_as_to_125
    (c : FearFraudCase) (caused : c.causedAct) (fraud : c.fraud)
    (noOtherLaw : ¬ OtherLaw125Invalidates c) :
    ValidAsToCanon125FearFraud c :=
  ⟨⟨caused, Or.inr fraud⟩, noOtherLaw⟩

theorem no_judicial_sentence_no_canon125_rescission (c : FearFraudCase)
    (none : ∀ sentence, ¬ c.sentenceEstablished sentence) :
    ¬ RescindedByCanon125 c := by
  intro rescinded
  rcases rescinded.2 with ⟨sentence, established, _⟩
  exact none sentence established

theorem competent_official_sentence_rescinds_under_canon125
    (c : FearFraudCase) (ground : Canon125FearOrFraud c)
    (sentence : RescissionSentence)
    (established : c.sentenceEstablished sentence)
    (judge : c.competentJudge sentence.judge)
    (target : sentence.target = c.actCase.act.id)
    (official : sentence.exOfficio) : RescindedByCanon125 c :=
  ⟨ground, sentence, established, judge, target, Or.inl official⟩

theorem c125_rescission_does_not_erase_initial_validity_route
    (c : FearFraudCase) (valid : ValidAsToCanon125FearFraud c)
    (sentence : RescissionSentence)
    (established : c.sentenceEstablished sentence)
    (judge : c.competentJudge sentence.judge)
    (target : sentence.target = c.actCase.act.id)
    (official : sentence.exOfficio) :
    ValidAsToCanon125FearFraud c ∧ RescindedByCanon125 c :=
  ⟨valid, competent_official_sentence_rescinds_under_canon125
    c valid.1 sentence established judge target official⟩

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
  aroseFromIgnorance : Prop
  aroseFromError : Prop
  concernsSubstance : Prop
  sineQuaNonCondition : Prop
  otherLaw : Option WitnessId
  otherLawInvalidates : WitnessId → ActId → Prop
  rescissionLaw : Option WitnessId
  rescissionPermitted : WitnessId → ActId → Prop

def HasErrorOrIgnorance (c : ErrorActCase) : Prop :=
  c.aroseFromIgnorance ∨ c.aroseFromError

def OtherLaw126Invalidates (c : ErrorActCase) : Prop :=
  ∃ witness, c.otherLaw = some witness ∧
    c.otherLawInvalidates witness c.actCase.act.id

def InvalidByCanon126 (c : ErrorActCase) : Prop :=
  HasErrorOrIgnorance c ∧
    (c.concernsSubstance ∨ c.sineQuaNonCondition)

/-- The default validity statement is local to c.126's error criterion.
It does not override invalidity from other canons or c.124 prerequisites. -/
def ValidAsToCanon126 (c : ErrorActCase) : Prop :=
  HasErrorOrIgnorance c ∧
    ¬ c.concernsSubstance ∧ ¬ c.sineQuaNonCondition ∧
    ¬ OtherLaw126Invalidates c

def RescissoryActionPossibleBy126 (c : ErrorActCase) : Prop :=
  HasErrorOrIgnorance c ∧
  ∃ witness, c.rescissionLaw = some witness ∧
    c.rescissionPermitted witness c.actCase.act.id

theorem substantial_error_invalidates_under_canon126 (c : ErrorActCase)
    (arose : HasErrorOrIgnorance c)
    (substantial : c.concernsSubstance ∨ c.sineQuaNonCondition) :
    InvalidByCanon126 c := ⟨arose, substantial⟩

theorem nonessential_error_valid_as_to_canon126 (c : ErrorActCase)
    (arose : HasErrorOrIgnorance c)
    (notSubstance : ¬ c.concernsSubstance)
    (notCondition : ¬ c.sineQuaNonCondition)
    (noOtherLaw : ¬ OtherLaw126Invalidates c) :
    ValidAsToCanon126 c :=
  ⟨arose, notSubstance, notCondition, noOtherLaw⟩

theorem invalid_and_default_valid_disjoint (c : ErrorActCase) :
    ¬ (InvalidByCanon126 c ∧ ValidAsToCanon126 c) := by
  intro both
  rcases both.1.2 with substance | condition
  · exact both.2.2.1 substance
  · exact both.2.2.2.1 condition

theorem identified_other_law_blocks_canon126_default (c : ErrorActCase)
    (witness : WitnessId) (named : c.otherLaw = some witness)
    (invalidates : c.otherLawInvalidates witness c.actCase.act.id) :
    ¬ ValidAsToCanon126 c := by
  intro valid
  exact valid.2.2.2 ⟨witness, named, invalidates⟩

theorem rescissory_action_can_coexist_with_default_validity (c : ErrorActCase)
    (valid : ValidAsToCanon126 c) (witness : WitnessId)
    (named : c.rescissionLaw = some witness)
    (permitted : c.rescissionPermitted witness c.actCase.act.id) :
    ValidAsToCanon126 c ∧ RescissoryActionPossibleBy126 c :=
  ⟨valid, valid.1, witness, named, permitted⟩

/-- Earlier overrestrictive fragment retained for compatibility. It does
not cover the juridic-act route of c.128 and must not be used as the complete
reparation rule; use `ReparationDutyByCanon128` below. -/
def repairGround (illegitimate damage malice negligence : Prop) : Prop :=
  illegitimate ∧ damage ∧ (malice ∨ negligence)

theorem damage_alone_not_repair : ¬ repairGround False True False False := by
  simp [repairGround]

/-- C.128's local Latin witness distinguishes an illegitimate juridic act
from any other act placed with fraud or fault. The damage relation is tied
to this act and victim; the actor and occurrence are tied to one model. -/
inductive DamageActKind where | juridic | other deriving DecidableEq, Repr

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
  damageInflictedBy : ActId → SubjectId → Prop
  illegitimate : Prop
  fraud : Prop
  negligence : Prop

inductive ReparationDutyByCanon128 (c : DamageCase) : Prop where
  | juridic : c.kind = .juridic → c.illegitimate →
      c.damageInflictedBy c.act.id c.victim → ReparationDutyByCanon128 c
  | otherFraud : c.kind = .other → c.illegitimate → c.fraud →
      c.damageInflictedBy c.act.id c.victim → ReparationDutyByCanon128 c
  | otherNegligence : c.kind = .other → c.illegitimate → c.negligence →
      c.damageInflictedBy c.act.id c.victim → ReparationDutyByCanon128 c

theorem juridic_damage_requires_reparation_without_fault_premise
    (c : DamageCase) (juridic : c.kind = .juridic)
    (unlawful : c.illegitimate)
    (damage : c.damageInflictedBy c.act.id c.victim) :
    ReparationDutyByCanon128 c :=
  ReparationDutyByCanon128.juridic juridic unlawful damage

theorem negligent_other_act_requires_reparation (c : DamageCase)
    (other : c.kind = .other) (unlawful : c.illegitimate)
    (fault : c.negligence) (damage : c.damageInflictedBy c.act.id c.victim) :
    ReparationDutyByCanon128 c :=
  ReparationDutyByCanon128.otherNegligence other unlawful fault damage

theorem repair_duty_requires_this_act_to_cause_damage (c : DamageCase)
    (duty : ReparationDutyByCanon128 c) :
    c.damageInflictedBy c.act.id c.victim := by
  cases duty with
  | juridic _ _ damage => exact damage
  | otherFraud _ _ _ damage => exact damage
  | otherNegligence _ _ _ damage => exact damage

theorem other_act_without_fraud_or_fault_no_canon128_duty (c : DamageCase)
    (other : c.kind = .other) (noFraud : ¬ c.fraud)
    (noFault : ¬ c.negligence) : ¬ ReparationDutyByCanon128 c := by
  intro duty
  cases duty with
  | juridic juridic _ _ => rw [other] at juridic; cases juridic
  | otherFraud _ _ fraud _ => exact noFraud fraud
  | otherNegligence _ _ fault _ => exact noFault fault

theorem damage_without_illegitimacy_no_canon128_duty (c : DamageCase)
    (legitimate : ¬ c.illegitimate) : ¬ ReparationDutyByCanon128 c := by
  intro duty
  cases duty with
  | juridic _ unlawful _ => exact legitimate unlawful
  | otherFraud _ unlawful _ _ => exact legitimate unlawful
  | otherNegligence _ unlawful _ _ => exact legitimate unlawful

end CanonLaw.Stage4.CollegialAndJuridicActs
