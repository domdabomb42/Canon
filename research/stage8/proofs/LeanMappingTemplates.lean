import CanonLaw.Stage4.CollegialVoting

/-! Reusable truth-preserving templates for the extracted propositional
fragment. These lemmas validate the Bool connective layer used by the IR. -/

theorem stage8_decide_and (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∧ q) = (decide p && decide q) := by simp

theorem stage8_decide_or (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by simp

theorem stage8_decide_not (p : Prop) [Decidable p] :
    decide (¬ p) = ! decide p := by simp

theorem stage8_prop_ite (condition whenTrue whenFalse : Prop) [Decidable condition] :
    (if condition then whenTrue else whenFalse) ↔
      ((condition ∧ whenTrue) ∨ (¬ condition ∧ whenFalse)) := by
  by_cases h : condition <;> simp [h]

theorem stage8_decide_implies (p q : Prop) [Decidable p] [Decidable q] :
    decide (p → q) = (! decide p || decide q) := by simp

theorem stage8_decide_nat_lt (a b : Nat) :
    decide (a < b) = decide ((a : Int) < (b : Int)) := by simp

theorem stage8_decide_nat_le (a b : Nat) :
    decide (a ≤ b) = decide ((a : Int) ≤ (b : Int)) := by simp

theorem stage8_cast_add (a b : Nat) :
    ((a + b : Nat) : Int) = (a : Int) + (b : Int) := by simp

theorem stage8_cast_mul (a b : Nat) :
    ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by simp

theorem stage8_nat_int_order_reflection (a b : Nat) :
    (a < b) ↔ ((a : Int) < (b : Int)) := by simp

theorem stage8_nat_int_le_reflection (a b : Nat) :
    (a ≤ b) ↔ ((a : Int) ≤ (b : Int)) := by simp

theorem stage8_nonnegative_int_has_nat_representative (z : Int) (h : 0 ≤ z) :
    ((Int.toNat z : Nat) : Int) = z := by omega

theorem stage8_nat_mul_constant_reflection (votes electorate : Nat) :
    (electorate < 2 * votes) ↔ ((electorate : Int) < 2 * (votes : Int)) := by norm_cast
