import CanonLaw.Review.Stage3GPilots

/-!
Stage 4B0 proposed adapters. Source scope: supplied locked Latin/English
witnesses for CIC 97 §§1–2, not a certification of law in force.
These definitions are local witness-specific classifications and a presumption
trigger. They are not global capacity or evidentiary judgments.
Calendar assignment and source/semantic approval remain separate.
-/
namespace CanonLaw.Stage4.Pilot97

open CanonLaw.Ontology

/-- A single model and instant, allowing classified age to be absent. -/
structure Case where
  model : CoherentFacts
  instant : Instant

/-- An age observation must agree with the same model, person and instant. -/
def validatedCompletedYears (c : Case) (p : PhysicalPersonId) (n : Nat) : Prop :=
  ∃ a : Age, c.model.ageAt p c.instant = some a ∧ a.completedYears = n

/-- The three classifications use existential positive age evidence, not
    the negation of the opposing classification. -/
def majorAge (c : Case) (p : PhysicalPersonId) : Prop :=
  ∃ n, validatedCompletedYears c p n ∧ 18 ≤ n

def minorAge (c : Case) (p : PhysicalPersonId) : Prop :=
  ∃ n, validatedCompletedYears c p n ∧ n < 18

def infantByAge (c : Case) (p : PhysicalPersonId) : Prop :=
  ∃ n, validatedCompletedYears c p n ∧ n < 7

/-- Only the source-specific minor presumption trigger; no factual inference. -/
def reasonPresumptionTriggered (c : Case) (p : PhysicalPersonId) : Prop :=
  ∃ n, validatedCompletedYears c p n ∧ 7 ≤ n ∧ n < 18

/-- Reuse the existing coherent age case without consuming its legacy reason Bool. -/
def ofAgeCase (a : CanonLaw.Ontology.Stage3GPilots.AgeCase) : Case :=
  ⟨a.model, a.instant⟩

theorem ofAgeCase_years (a : CanonLaw.Ontology.Stage3GPilots.AgeCase) :
    validatedCompletedYears (ofAgeCase a) a.person a.age.completedYears :=
  ⟨a.age, a.age_matches, rfl⟩

theorem completed_years_unique (c : Case) (p : PhysicalPersonId) (n k : Nat)
    (hn : validatedCompletedYears c p n) (hk : validatedCompletedYears c p k) : n = k := by
  rcases hn with ⟨a, ha, han⟩
  rcases hk with ⟨b, hb, hbk⟩
  have hab := age_unique c.model p c.instant a b ha hb
  exact han.symm.trans ((congrArg Age.completedYears hab).trans hbk)

theorem major_from_years (c : Case) (p : PhysicalPersonId) (n : Nat)
    (h : validatedCompletedYears c p n) (h18 : 18 ≤ n) : majorAge c p :=
  ⟨n, h, h18⟩

theorem minor_from_years (c : Case) (p : PhysicalPersonId) (n : Nat)
    (h : validatedCompletedYears c p n) (h18 : n < 18) : minorAge c p :=
  ⟨n, h, h18⟩

theorem major_minor_disjoint (c : Case) (p : PhysicalPersonId) :
    ¬ (majorAge c p ∧ minorAge c p) := by
  intro h
  rcases h.1 with ⟨n, hn, hn18⟩
  rcases h.2 with ⟨k, hk, hk18⟩
  have heq := completed_years_unique c p n k hn hk
  rw [← heq] at hk18
  exact (Nat.not_lt_of_ge hn18) hk18

theorem classified_age_partition (c : Case) (p : PhysicalPersonId) (n : Nat)
    (h : validatedCompletedYears c p n) : majorAge c p ∨ minorAge c p := by
  by_cases h18 : n < 18
  · exact Or.inr (minor_from_years c p n h h18)
  · exact Or.inl (major_from_years c p n h (Nat.le_of_not_lt h18))

theorem infant_implies_minor (c : Case) (p : PhysicalPersonId)
    (h : infantByAge c p) : minorAge c p := by
  rcases h with ⟨n, hn, h7⟩
  exact ⟨n, hn, Nat.lt_trans h7 (by decide : 7 < 18)⟩

theorem presumption_implies_minor (c : Case) (p : PhysicalPersonId)
    (h : reasonPresumptionTriggered c p) : minorAge c p := by
  rcases h with ⟨n, hn, _, h18⟩
  exact ⟨n, hn, h18⟩

theorem infant_presumption_disjoint (c : Case) (p : PhysicalPersonId) :
    ¬ (infantByAge c p ∧ reasonPresumptionTriggered c p) := by
  intro h
  rcases h.1 with ⟨n, hn, hn7⟩
  rcases h.2 with ⟨k, hk, hk7, _⟩
  have heq := completed_years_unique c p n k hn hk
  rw [← heq] at hk7
  exact (Nat.not_lt_of_ge hk7) hn7

theorem no_years_from_missing (c : Case) (p : PhysicalPersonId)
    (h : c.model.ageAt p c.instant = none) (n : Nat) :
    ¬ validatedCompletedYears c p n := by
  intro hy
  rcases hy with ⟨a, ha, _⟩
  rw [h] at ha
  cases ha

/-- Absence of a classification supplies neither affirmative age status.
    These are non-derivability facts about the local classifications only. -/
theorem missing_age_no_classification (c : Case) (p : PhysicalPersonId)
    (h : c.model.ageAt p c.instant = none) :
    ¬ majorAge c p ∧ ¬ minorAge c p ∧ ¬ infantByAge c p ∧
    ¬ reasonPresumptionTriggered c p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    rcases hm with ⟨n, hn, _⟩
    exact no_years_from_missing c p h n hn
  · intro hm
    rcases hm with ⟨n, hn, _⟩
    exact no_years_from_missing c p h n hn
  · intro hi
    rcases hi with ⟨n, hn, _⟩
    exact no_years_from_missing c p h n hn
  · intro hr
    rcases hr with ⟨n, hn, _, _⟩
    exact no_years_from_missing c p h n hn

/-- Boundary probes condition on a coherent supplied completed-year assignment. -/
theorem boundary_six (c : Case) (p : PhysicalPersonId)
    (h : validatedCompletedYears c p 6) : infantByAge c p :=
  ⟨6, h, by decide⟩

theorem boundary_seven (c : Case) (p : PhysicalPersonId)
    (h : validatedCompletedYears c p 7) :
    reasonPresumptionTriggered c p ∧ ¬ infantByAge c p := by
  have hr : reasonPresumptionTriggered c p := ⟨7, h, by decide, by decide⟩
  exact ⟨hr, fun hi => infant_presumption_disjoint c p ⟨hi, hr⟩⟩

theorem boundary_seventeen (c : Case) (p : PhysicalPersonId)
    (h : validatedCompletedYears c p 17) : minorAge c p :=
  ⟨17, h, by decide⟩

theorem boundary_eighteen (c : Case) (p : PhysicalPersonId)
    (h : validatedCompletedYears c p 18) : majorAge c p ∧ ¬ minorAge c p := by
  have hm : majorAge c p := ⟨18, h, by decide⟩
  exact ⟨hm, fun hn => major_minor_disjoint c p ⟨hm, hn⟩⟩

end CanonLaw.Stage4.Pilot97
