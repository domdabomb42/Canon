import CanonLaw.Core.Coherence

/-! Local witness scope: CIC 1983 cc.129–144. Only typed factual and mandate
prerequisites are represented. No general competence judgment is derived. -/
namespace CanonLaw.Stage4.Governance

open CanonLaw.Ontology

inductive PowerKind where | legislative | executive | judicial deriving Repr, DecidableEq
inductive Forum where | external | internal deriving Repr, DecidableEq

structure Mandate where
  grantor : SubjectId
  delegate : SubjectId
  jurisdiction : JurisdictionId
  start : Instant
  finish : Instant
  ordered : start.tick ≤ finish.tick
  coversMatter : ActId → Prop
  coversPerson : SubjectId → Prop
  revokedAt : Instant → Prop

def withinMandate (m : Mandate) (act : ActId) (affected : SubjectId)
    (t : Instant) : Prop :=
  m.start.tick ≤ t.tick ∧ t.tick ≤ m.finish.tick ∧
  m.coversMatter act ∧ m.coversPerson affected ∧ ¬ m.revokedAt t

def delegatedExecutionGround (facts : CoherentFacts) (m : Mandate)
    (act : ActId) (affected : SubjectId) (t : Instant) : Prop :=
  facts.facts.delegatedBy m.grantor m.delegate m.jurisdiction t ∧
    withinMandate m act affected t

theorem outside_matter_blocks_delegate (facts : CoherentFacts) (m : Mandate)
    (act : ActId) (affected : SubjectId) (t : Instant)
    (outside : ¬ m.coversMatter act) :
    ¬ delegatedExecutionGround facts m act affected t := by
  intro h
  exact outside h.2.2.2.1

theorem revoked_mandate_blocks_delegate (facts : CoherentFacts) (m : Mandate)
    (act : ActId) (affected : SubjectId) (t : Instant)
    (revoked : m.revokedAt t) :
    ¬ delegatedExecutionGround facts m act affected t := by
  intro h
  exact h.2.2.2.2.2 revoked

structure OrdinaryOfficePower where
  office : OfficeId
  jurisdiction : JurisdictionId
  powerKind : PowerKind
  attachedByLaw : Prop

def ordinaryGround (facts : CoherentFacts) (holder : PhysicalPersonId)
    (power : OrdinaryOfficePower) (t : Instant) : Prop :=
  power.attachedByLaw ∧ facts.facts.officeHeld holder power.office t

theorem ordinary_requires_office_at_time (facts : CoherentFacts)
    (holder : PhysicalPersonId) (power : OrdinaryOfficePower) (t : Instant)
    (h : ordinaryGround facts holder power t) :
    facts.facts.officeHeld holder power.office t := h.2

theorem officeholding_alone_not_ordinary_power :
    ∃ attached held : Prop, held ∧ ¬ (attached ∧ held) := by
  exact ⟨False, True, trivial, by simp⟩

/-- c.144's common-error and positive-probable-doubt routes are distinguished
as inputs. This does not decide that either condition is legally established. -/
def supplyTrigger (commonError positiveProbableDoubt : Prop) : Prop :=
  commonError ∨ positiveProbableDoubt

theorem no_supply_trigger_without_either (e d : Prop)
    (he : ¬ e) (hd : ¬ d) : ¬ supplyTrigger e d := by
  intro h
  cases h with
  | inl h => exact he h
  | inr h => exact hd h

/-- Canon 141 concerns several mandates for one affair granted in temporal
succession. The list order is certified by the case, and revocation is a
dated fact rather than a Boolean flag. -/
structure SuccessiveGrant where
  mandate : Mandate
  grantedAt : Instant
  revokedOn : Option Instant

def unrevokedAt (g : SuccessiveGrant) (t : Instant) : Prop :=
  match g.revokedOn with
  | none => True
  | some r => t.tick < r.tick

instance (g : SuccessiveGrant) (t : Instant) : Decidable (unrevokedAt g t) := by
  unfold unrevokedAt
  cases g.revokedOn <;> infer_instance

structure SuccessiveDelegations where
  facts : CoherentFacts
  affair : ActId
  grants : List SuccessiveGrant
  chronology : grants.Pairwise (fun a b => a.grantedAt.tick < b.grantedAt.tick)
  sameAffair : ∀ g ∈ grants, g.mandate.coversMatter affair
  actuallyDelegated : ∀ g ∈ grants,
    facts.facts.delegatedBy g.mandate.grantor g.mandate.delegate
      g.mandate.jurisdiction g.grantedAt
  revocationCoherent : ∀ g ∈ grants, ∀ t,
    g.mandate.revokedAt t ↔ ¬ unrevokedAt g t

def firstUnrevoked? : List SuccessiveGrant → Instant → Option SuccessiveGrant
  | [], _ => none
  | g :: rest, t =>
      if unrevokedAt g t then some g else firstUnrevoked? rest t

def responsibleDelegate? (c : SuccessiveDelegations) (t : Instant) :
    Option SubjectId :=
  (firstUnrevoked? c.grants t).map (fun g => g.mandate.delegate)

theorem first_unrevoked_is_active (grants : List SuccessiveGrant)
    (t : Instant) (g : SuccessiveGrant)
    (chosen : firstUnrevoked? grants t = some g) : unrevokedAt g t := by
  induction grants with
  | nil => simp [firstUnrevoked?] at chosen
  | cons head rest ih =>
    by_cases active : unrevokedAt head t
    · simp [firstUnrevoked?, active] at chosen
      rw [← chosen]
      exact active
    · simp [firstUnrevoked?, active] at chosen
      exact ih chosen

theorem first_unrevoked_is_listed (grants : List SuccessiveGrant)
    (t : Instant) (g : SuccessiveGrant)
    (chosen : firstUnrevoked? grants t = some g) : g ∈ grants := by
  induction grants with
  | nil => simp [firstUnrevoked?] at chosen
  | cons head rest ih =>
    by_cases active : unrevokedAt head t
    · simp [firstUnrevoked?, active] at chosen
      simp [← chosen]
    · simp [firstUnrevoked?, active] at chosen
      exact List.mem_cons_of_mem head (ih chosen)

theorem chosen_delegate_has_same_affair_and_unrevoked_mandate
    (c : SuccessiveDelegations) (t : Instant) (g : SuccessiveGrant)
    (chosen : firstUnrevoked? c.grants t = some g) :
    g.mandate.coversMatter c.affair ∧
    ¬ g.mandate.revokedAt t ∧
    c.facts.facts.delegatedBy g.mandate.grantor g.mandate.delegate
      g.mandate.jurisdiction g.grantedAt := by
  have listed := first_unrevoked_is_listed c.grants t g chosen
  have active := first_unrevoked_is_active c.grants t g chosen
  exact ⟨c.sameAffair g listed,
    fun revoked => (c.revocationCoherent g listed t).mp revoked active,
    c.actuallyDelegated g listed⟩

theorem earlier_unrevoked_mandate_has_priority
    (a b : SuccessiveGrant) (t : Instant)
    (_chronology : a.grantedAt.tick < b.grantedAt.tick)
    (active : unrevokedAt a t) :
    firstUnrevoked? [a, b] t = some a := by
  simp [firstUnrevoked?, active]

theorem revoked_earlier_mandate_yields_to_later
    (a b : SuccessiveGrant) (t : Instant)
    (_chronology : a.grantedAt.tick < b.grantedAt.tick)
    (revoked : ¬ unrevokedAt a t)
    (active : unrevokedAt b t) :
    firstUnrevoked? [a, b] t = some b := by
  simp [firstUnrevoked?, revoked, active]

theorem no_unrevoked_mandate_no_responsible_delegate
    (a b : SuccessiveGrant) (t : Instant)
    (aRevoked : ¬ unrevokedAt a t) (bRevoked : ¬ unrevokedAt b t) :
    firstUnrevoked? [a, b] t = none := by
  simp [firstUnrevoked?, aRevoked, bRevoked]

end CanonLaw.Stage4.Governance
