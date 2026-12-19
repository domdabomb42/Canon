import CanonLaw.Stage4.SimpleOfficeNorms

/-! C.189 §§1–4, local witness in
`data/processed/reconciled-candidate-inventory.json`. The resignation act,
acceptance, communication, revocation and any later title are separate. -/
namespace CanonLaw.Stage4.OfficeResignationProcedure

open CanonLaw.Ontology

inductive ResignationForm where | writing | oral deriving DecidableEq

structure OfficeResignationProcedure where
  facts : FactualModel
  holder : PhysicalPersonId
  office : OfficeId
  resignedAt : Instant
  resignationAct : ActId
  actor : facts.participant resignationAct (.physical holder) .actor
  holdsAtResignation : facts.officeHeld holder office resignedAt
  provisionAuthority : SubjectId
  competentForProvision : SubjectId → OfficeId → Prop
  addressedTo : ActId → SubjectId → Prop
  form : ResignationForm
  written : ActId → Prop
  witnesses : List PhysicalPersonId
  witnessesDistinct : witnesses.Nodup
  witnessesHeard : PhysicalPersonId → ActId → Prop
  justCause : ActId → Prop
  proportionateCause : ActId → Prop
  acceptanceRequired : Prop
  acceptance : Option (ActId × Instant)
  acceptanceBy : ActId → SubjectId → Prop
  acceptanceOf : ActId → ActId → Prop
  communicatedAt : Option Instant
  communicationByHolder : ActId → PhysicalPersonId → Instant → Prop
  lawfulCommunication : ActId → Prop
  threeMonthsAfter : Instant → Instant
  revocation : Option (ActId × Instant)
  revocationByHolder : ActId → PhysicalPersonId → Prop
  laterTitle : Option ActId
  provisionByOtherTitle : ActId → PhysicalPersonId → OfficeId → Prop

def FormValidByCanon189p1 (c : OfficeResignationProcedure) : Prop :=
  c.competentForProvision c.provisionAuthority c.office ∧
  c.addressedTo c.resignationAct c.provisionAuthority ∧
  (match c.form with
   | .writing => c.written c.resignationAct
   | .oral => 2 ≤ c.witnesses.length ∧
       ∀ witness, witness ∈ c.witnesses →
         c.witnessesHeard witness c.resignationAct)

theorem oral_resignation_with_one_witness_lacks_valid_form
    (c : OfficeResignationProcedure) (witness : PhysicalPersonId)
    (oral : c.form = .oral) (one : c.witnesses = [witness]) :
    ¬ FormValidByCanon189p1 c := by
  intro valid
  have count : 2 ≤ c.witnesses.length := by
    unfold FormValidByCanon189p1 at valid
    rw [oral] at valid
    exact valid.2.2.1
  rw [one] at count
  exact (by decide : ¬ 2 ≤ 1) count

theorem writing_still_requires_correct_provision_authority
    (c : OfficeResignationProcedure)
    (wrong : ¬ c.competentForProvision c.provisionAuthority c.office) :
    ¬ FormValidByCanon189p1 c := by
  intro valid
  exact wrong valid.1

def AcceptanceAllowedByCanon189p2 (c : OfficeResignationProcedure) : Prop :=
  c.justCause c.resignationAct ∧
  c.proportionateCause c.resignationAct

def AcceptanceDutyByCanon189p2 (c : OfficeResignationProcedure) : Prop :=
  (∃ act time, c.acceptance = some (act, time) ∧
    c.acceptanceBy act c.provisionAuthority ∧
    c.acceptanceOf act c.resignationAct) →
  AcceptanceAllowedByCanon189p2 c

theorem acceptance_without_proportionate_cause_violates_canon189
    (c : OfficeResignationProcedure)
    (accepted : ∃ act time, c.acceptance = some (act, time) ∧
      c.acceptanceBy act c.provisionAuthority ∧
      c.acceptanceOf act c.resignationAct)
    (notProportionate : ¬ c.proportionateCause c.resignationAct) :
    ¬ AcceptanceDutyByCanon189p2 c := by
  intro duty
  exact notProportionate (duty accepted).2

def TimelyAcceptanceByCanon189p3 (c : OfficeResignationProcedure) : Prop :=
  ∃ act time, c.acceptance = some (act, time) ∧
    c.acceptanceBy act c.provisionAuthority ∧
    c.acceptanceOf act c.resignationAct ∧
    c.resignedAt.tick ≤ time.tick ∧
    time.tick ≤ (c.threeMonthsAfter c.resignedAt).tick

inductive EffectByCanon189p3 (c : OfficeResignationProcedure) :
    Instant → Prop where
  | accepted (act : ActId) (time : Instant) :
      FormValidByCanon189p1 c → c.acceptanceRequired →
      c.acceptance = some (act, time) →
      c.acceptanceBy act c.provisionAuthority →
      c.acceptanceOf act c.resignationAct →
      c.resignedAt.tick ≤ time.tick →
      time.tick ≤ (c.threeMonthsAfter c.resignedAt).tick →
      EffectByCanon189p3 c time
  | communicated (time : Instant) :
      FormValidByCanon189p1 c → ¬ c.acceptanceRequired →
      c.communicatedAt = some time →
      c.communicationByHolder c.resignationAct c.holder time →
      c.lawfulCommunication c.resignationAct →
      EffectByCanon189p3 c time

theorem acceptance_after_three_months_has_no_canon189_effect
    (c : OfficeResignationProcedure) (late : ∀ act time,
      c.acceptance = some (act, time) →
      (c.threeMonthsAfter c.resignedAt).tick < time.tick)
    (required : c.acceptanceRequired) :
    ¬ ∃ time, EffectByCanon189p3 c time := by
  intro h
  rcases h with ⟨time, effect⟩
  cases effect with
  | accepted act time _ _ selected _ _ _ within =>
    exact (Nat.not_lt_of_ge within) (late act time selected)
  | communicated _ _ noAcceptance _ _ _ => exact noAcceptance required

theorem identified_timely_acceptance_gives_resignation_effect_under_canon189p3
    (c : OfficeResignationProcedure) (act : ActId) (time : Instant)
    (validForm : FormValidByCanon189p1 c)
    (required : c.acceptanceRequired)
    (selected : c.acceptance = some (act, time))
    (competent : c.acceptanceBy act c.provisionAuthority)
    (ofResignation : c.acceptanceOf act c.resignationAct)
    (afterResignation : c.resignedAt.tick ≤ time.tick)
    (withinThreeMonths : time.tick ≤ (c.threeMonthsAfter c.resignedAt).tick) :
    EffectByCanon189p3 c time :=
  .accepted act time validForm required selected competent ofResignation
    afterResignation withinThreeMonths

def RevocableByCanon189p4 (c : OfficeResignationProcedure) : Prop :=
  ∃ act time, c.revocation = some (act, time) ∧
    c.revocationByHolder act c.holder ∧
    ∀ effectTime, EffectByCanon189p3 c effectTime →
      time.tick < effectTime.tick

theorem revocation_after_effect_is_unavailable
    (c : OfficeResignationProcedure) (effectTime : Instant)
    (effect : EffectByCanon189p3 c effectTime)
    (late : ∀ act time, c.revocation = some (act, time) →
      effectTime.tick ≤ time.tick) :
    ¬ RevocableByCanon189p4 c := by
  intro revocable
  rcases revocable with ⟨act, time, selected, _, before⟩
  exact (Nat.not_lt_of_ge (late act time selected))
    (before effectTime effect)

def ReacquiredByOtherTitleByCanon189p4
    (c : OfficeResignationProcedure) : Prop :=
  ∃ act, c.laterTitle = some act ∧
    c.provisionByOtherTitle act c.holder c.office

theorem no_other_title_no_canon189_reacquisition_route
    (c : OfficeResignationProcedure)
    (none : c.laterTitle = none) :
    ¬ ReacquiredByOtherTitleByCanon189p4 c := by
  intro h
  rcases h with ⟨act, selected, _⟩
  rw [none] at selected
  cases selected

end CanonLaw.Stage4.OfficeResignationProcedure
