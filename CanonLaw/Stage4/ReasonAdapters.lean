import CanonLaw.Stage4.AgeAdapters

/-!
Stage 4B0 draft witness-specific model of CIC 97 §2 and 99.
The factual assessment of habitual lack of reason is supplied, not calculated.
Neither the model nor its evidence constitutes a finding of law in force.
No blanket transfer of infant legal effects, capacity or penal consequences.
-/
namespace CanonLaw.Stage4.Pilot99

open CanonLaw.Ontology

/-- An explicit extension of one coherent person/time model. The relation
    represents an objective domain fact, not a legal conclusion or report. -/
structure ReasonCase where
  ageCase : Pilot97.Case
  habitualLackAt : PhysicalPersonId → Instant → Prop

structure HabitualClaim where
  person : PhysicalPersonId
  instant : Instant

def HabitualClaim.holds (c : ReasonCase) (q : HabitualClaim) : Prop :=
  c.habitualLackAt q.person q.instant

structure ReasonReport where
  item : EvidenceItem
  content : HabitualClaim
  polarity : Polarity

structure ReasonFinding where
  content : HabitualClaim
  polarity : Polarity
  finder : SubjectId
  foundAt : Instant

structure ReasonEvidence where
  reported : ReasonReport → Prop
  accepted : ReasonFinding → Prop

def PositiveSound (c : ReasonCase) (e : ReasonEvidence) : Prop :=
  ∀ f, e.accepted f → f.polarity = .positive → f.content.holds c

def NegativeSound (c : ReasonCase) (e : ReasonEvidence) : Prop :=
  ∀ f, e.accepted f → f.polarity = .negative → ¬ f.content.holds c

/-- The caller must prove this proposition; a report or an unchecked Boolean
    cannot supply it. The time is the same instant as the age context. -/
def establishedHabitualLackOfReason (c : ReasonCase) (p : PhysicalPersonId) : Prop :=
  c.habitualLackAt p c.ageCase.instant

theorem positive_finding_establishes (c : ReasonCase) (e : ReasonEvidence)
    (sound : PositiveSound c e) (f : ReasonFinding)
    (accepted : e.accepted f) (positive : f.polarity = .positive)
    (p : PhysicalPersonId) (same : f.content = ⟨p, c.ageCase.instant⟩) :
    establishedHabitualLackOfReason c p := by
  have h := sound f accepted positive
  rw [same] at h
  exact h

theorem negative_finding_establishes (c : ReasonCase) (e : ReasonEvidence)
    (sound : NegativeSound c e) (f : ReasonFinding)
    (accepted : e.accepted f) (negative : f.polarity = .negative)
    (p : PhysicalPersonId) (same : f.content = ⟨p, c.ageCase.instant⟩) :
    ¬ establishedHabitualLackOfReason c p := by
  have h := sound f accepted negative
  rw [same] at h
  exact h

theorem opposite_findings_not_both_sound (c : ReasonCase) (e : ReasonEvidence)
    (posSound : PositiveSound c e) (negSound : NegativeSound c e)
    (a b : ReasonFinding) (same : a.content = b.content)
    (ha : e.accepted a) (hb : e.accepted b)
    (pa : a.polarity = .positive) (pb : b.polarity = .negative) : False := by
  have hp := posSound a ha pa
  rw [same] at hp
  exact (negSound b hb pb) hp

/-- Two witness-specific routes to the same deemed status. This is not an
    exhaustive definition of every possible capacity restriction. -/
inductive DeemedNonSelfResponsible (c : ReasonCase) (p : PhysicalPersonId) : Prop where
  | byAge : Pilot97.infantByAge c.ageCase p → DeemedNonSelfResponsible c p
  | byHabitualLack : establishedHabitualLackOfReason c p → DeemedNonSelfResponsible c p

def deemedNonSelfResponsible (c : ReasonCase) (p : PhysicalPersonId) : Prop :=
  DeemedNonSelfResponsible c p

/-- Canon 97 §2 supplies a presumption at seven for a minor. This is a
legal presumption, not an objective assertion about actual use of reason. -/
inductive PresumedUseOfReason (c : ReasonCase) (p : PhysicalPersonId) : Prop where
  | fromAge : Pilot97.reasonPresumptionTriggered c.ageCase p →
      PresumedUseOfReason c p

theorem canon97_reason_presumption (c : ReasonCase) (p : PhysicalPersonId)
    (h : Pilot97.reasonPresumptionTriggered c.ageCase p) :
    PresumedUseOfReason c p := PresumedUseOfReason.fromAge h

theorem infant_not_presumed_by_age (c : ReasonCase) (p : PhysicalPersonId)
    (h : Pilot97.infantByAge c.ageCase p) :
    ¬ PresumedUseOfReason c p := by
  intro presumed
  cases presumed with
  | fromAge trigger =>
    exact Pilot97.infant_presumption_disjoint c.ageCase p ⟨h, trigger⟩

theorem seven_year_boundary_presumed (c : ReasonCase) (p : PhysicalPersonId)
    (h : Pilot97.validatedCompletedYears c.ageCase p 7) :
    PresumedUseOfReason c p ∧ ¬ Pilot97.infantByAge c.ageCase p := by
  have boundary := Pilot97.boundary_seven c.ageCase p h
  exact ⟨canon97_reason_presumption c p boundary.1, boundary.2⟩

/-- The legal assimilation of c.99 only; not actual infancy or a claim that
    every norm concerning infants automatically transfers. -/
inductive LegallyAssimilatedToInfant (c : ReasonCase) (p : PhysicalPersonId) : Prop where
  | byHabitualLack : establishedHabitualLackOfReason c p → LegallyAssimilatedToInfant c p

def legallyAssimilatedToInfant (c : ReasonCase) (p : PhysicalPersonId) : Prop :=
  LegallyAssimilatedToInfant c p

theorem canon97_infant_deeming (c : ReasonCase) (p : PhysicalPersonId)
    (h : Pilot97.infantByAge c.ageCase p) : deemedNonSelfResponsible c p :=
  DeemedNonSelfResponsible.byAge h

theorem canon99_two_effects (c : ReasonCase) (p : PhysicalPersonId)
    (h : establishedHabitualLackOfReason c p) :
    deemedNonSelfResponsible c p ∧ legallyAssimilatedToInfant c p :=
  ⟨DeemedNonSelfResponsible.byHabitualLack h, LegallyAssimilatedToInfant.byHabitualLack h⟩

theorem accepted_sound_finding_two_effects (c : ReasonCase) (e : ReasonEvidence)
    (sound : PositiveSound c e) (f : ReasonFinding)
    (accepted : e.accepted f) (positive : f.polarity = .positive)
    (p : PhysicalPersonId) (same : f.content = ⟨p, c.ageCase.instant⟩) :
    deemedNonSelfResponsible c p ∧ legallyAssimilatedToInfant c p :=
  canon99_two_effects c p (positive_finding_establishes c e sound f accepted positive p same)

/-- A negative factual finding blocks this specific assimilation route,
    not other legal effects or an age-based deeming. -/
theorem no_assimilation_without_trigger (c : ReasonCase) (p : PhysicalPersonId)
    (h : ¬ establishedHabitualLackOfReason c p) : ¬ legallyAssimilatedToInfant c p := by
  intro a
  change LegallyAssimilatedToInfant c p at a
  cases a with
  | byHabitualLack hL => exact h hL

/-- Majority, legal assimilation and non-self-responsibility can coexist.
    This does not establish general exercise of rights under c.98. -/
theorem adult_assimilation_separate_from_age (c : ReasonCase) (p : PhysicalPersonId)
    (hAge : Pilot97.majorAge c.ageCase p)
    (hLack : establishedHabitualLackOfReason c p) :
    Pilot97.majorAge c.ageCase p ∧ legallyAssimilatedToInfant c p ∧
    deemedNonSelfResponsible c p ∧ ¬ Pilot97.infantByAge c.ageCase p := by
  have h := canon99_two_effects c p hLack
  refine ⟨hAge, h.2, h.1, ?_⟩
  intro infant
  exact Pilot97.major_minor_disjoint c.ageCase p
    ⟨hAge, Pilot97.infant_implies_minor c.ageCase p infant⟩

/-- The age trigger of a presumption can coexist with an established lack
    of reason. This is not a derivation of actual reason or a rebuttal ruling. -/
theorem presumption_trigger_can_coexist_with_lack (c : ReasonCase) (p : PhysicalPersonId)
    (hAge : Pilot97.validatedCompletedYears c.ageCase p 7)
    (hLack : establishedHabitualLackOfReason c p) :
    Pilot97.reasonPresumptionTriggered c.ageCase p ∧ legallyAssimilatedToInfant c p :=
  ⟨(Pilot97.boundary_seven c.ageCase p hAge).1, (canon99_two_effects c p hLack).2⟩

/-- Neither a positive nor negative accepted finding is supplied. -/
def emptyAccepted : ReasonEvidence where
  reported := fun _ => True
  accepted := fun _ => False

theorem empty_evidence_sound_both (c : ReasonCase) :
    PositiveSound c emptyAccepted ∧ NegativeSound c emptyAccepted := by
  constructor
  · intro f hf _
    exact False.elim hf
  · intro f hf _
    exact False.elim hf

/-- Model comparison: the same age context and evidence can coexist with
    opposite factual states. No accepted finding is manufactured. -/
theorem absence_of_findings_underdetermines (a : Pilot97.Case) (p : PhysicalPersonId) :
    ∃ c d : ReasonCase, c.ageCase = a ∧ d.ageCase = a ∧
      PositiveSound c emptyAccepted ∧ NegativeSound c emptyAccepted ∧
      PositiveSound d emptyAccepted ∧ NegativeSound d emptyAccepted ∧
      establishedHabitualLackOfReason c p ∧ ¬ establishedHabitualLackOfReason d p := by
  let c : ReasonCase := ⟨a, fun _ _ => True⟩
  let d : ReasonCase := ⟨a, fun _ _ => False⟩
  have hc := empty_evidence_sound_both c
  have hd := empty_evidence_sound_both d
  exact ⟨c, d, rfl, rfl, hc.1, hc.2, hd.1, hd.2, True.intro, fun h => h⟩

/-- Witness models show the adult/assimilation combination is satisfiable
    whenever the base model has an adult age classification. -/
theorem adult_assimilation_witness (a : Pilot97.Case) (p : PhysicalPersonId)
    (hAge : Pilot97.majorAge a p) :
    ∃ c : ReasonCase, c.ageCase = a ∧ legallyAssimilatedToInfant c p ∧
      Pilot97.majorAge c.ageCase p ∧ ¬ Pilot97.infantByAge c.ageCase p := by
  let c : ReasonCase := ⟨a, fun _ _ => True⟩
  have h := adult_assimilation_separate_from_age c p hAge True.intro
  exact ⟨c, rfl, h.2.1, h.1, h.2.2.2⟩

/-- Explicitly show the age-based deeming does not imply habitual lack. -/
theorem infant_deeming_without_habitual_lack (a : Pilot97.Case) (p : PhysicalPersonId)
    (hAge : Pilot97.infantByAge a p) :
    ∃ c : ReasonCase, c.ageCase = a ∧ deemedNonSelfResponsible c p ∧
      ¬ establishedHabitualLackOfReason c p := by
  let c : ReasonCase := ⟨a, fun _ _ => False⟩
  exact ⟨c, rfl, canon97_infant_deeming c p hAge, fun h => h⟩

end CanonLaw.Stage4.Pilot99
