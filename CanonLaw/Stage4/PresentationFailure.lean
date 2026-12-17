import CanonLaw.Stage4.PresentationAndElectionTime

/-! C.162, local witness in
`data/processed/reconciled-candidate-inventory.json`. The negative
presentation route requires a complete history for the same presenter and
office. The second route uses two distinct actual presentations and two
unsuitability findings by the installer. Free provision still needs the
proper ordinary's assent. -/
namespace CanonLaw.Stage4.PresentationFailure

open CanonLaw.Ontology
open CanonLaw.Stage4.PresentationAndElectionTime

structure PresentationHistory where
  presenter : SubjectId
  office : OfficeId
  installer : SubjectId
  presentations : List PresentationCase
  replacements : List ReplacementCase
  presentedFor : ActId → SubjectId → OfficeId → Prop
  completePresentations : ∀ act,
    presentedFor act presenter office →
    ∃ p, p ∈ presentations ∧ p.presentation = act
  scopedPresentations : ∀ p, p ∈ presentations →
    p.presenter = presenter ∧ p.office = office ∧ p.installer = installer
  replacementOccurred : ReplacementCase → Prop
  completeReplacements : ∀ r, replacementOccurred r → r ∈ replacements
  scopedReplacements : ∀ r, r ∈ replacements →
    r.presentation ∈ presentations
  findings : ActId → SubjectId → ActId → PhysicalPersonId → Prop
  findingOccurredAt : ActId → Instant → Prop

def NoTimelyPresentationByCanon162 (c : PresentationHistory) : Prop :=
  (∀ p, p ∈ c.presentations → ¬ TimelyByCanon158p1 p) ∧
  (∀ r, r ∈ c.replacements →
    ¬ FirstReplacementByCanon161p1 r ∧
    ¬ RenunciationOrDeathReplacementByCanon161p2 r)

def TwiceUnsuitableByCanon162 (c : PresentationHistory) : Prop :=
  ∃ first second, first ∈ c.presentations ∧
    second ∈ c.presentations ∧
    first.presentation ≠ second.presentation ∧
    first.presentedAt.tick < second.presentedAt.tick ∧
    (∃ finding time, c.findings finding c.installer
      first.presentation first.candidate ∧
      c.findingOccurredAt finding time ∧
      first.presentedAt.tick ≤ time.tick) ∧
    (∃ finding time, c.findings finding c.installer
      second.presentation second.candidate ∧
      c.findingOccurredAt finding time ∧
      second.presentedAt.tick ≤ time.tick)

inductive PresentationRightLostByCanon162
    (c : PresentationHistory) : Prop where
  | noTimelyPresentation : NoTimelyPresentationByCanon162 c →
      PresentationRightLostByCanon162 c
  | twiceUnsuitable : TwiceUnsuitableByCanon162 c →
      PresentationRightLostByCanon162 c

structure FreeProvisionAfterPresentationLoss where
  history : PresentationHistory
  provider : SubjectId
  sameInstaller : provider = history.installer
  appointee : PhysicalPersonId
  properOrdinary : SubjectId
  ordinaryOf : SubjectId → PhysicalPersonId → Prop
  identifiedOrdinary : ordinaryOf properOrdinary appointee
  provisionAct : ActId
  provides : ActId → SubjectId → OfficeId → PhysicalPersonId → Prop
  assentAct : ActId
  assents : ActId → SubjectId → ActId → Prop

def FreeProvisionByCanon162
    (c : FreeProvisionAfterPresentationLoss) : Prop :=
  PresentationRightLostByCanon162 c.history ∧
  c.provides c.provisionAct c.provider c.history.office c.appointee ∧
  c.assents c.assentAct c.properOrdinary c.provisionAct

theorem two_distinct_unsuitable_presentations_lose_right
    (c : PresentationHistory) (twice : TwiceUnsuitableByCanon162 c) :
    PresentationRightLostByCanon162 c := .twiceUnsuitable twice

theorem missing_ordinary_assent_blocks_free_provision
    (c : FreeProvisionAfterPresentationLoss)
    (noAssent : ¬ c.assents c.assentAct c.properOrdinary
      c.provisionAct) :
    ¬ FreeProvisionByCanon162 c :=
  fun provision => noAssent provision.2.2

theorem unlisted_timely_presentation_refutes_completed_history
    (c : PresentationHistory) (act : ActId)
    (presented : c.presentedFor act c.presenter c.office)
    (unlisted : ∀ p, p ∈ c.presentations → p.presentation ≠ act) :
    False := by
  rcases c.completePresentations act presented with ⟨p, member, same⟩
  exact unlisted p member same

end CanonLaw.Stage4.PresentationFailure
