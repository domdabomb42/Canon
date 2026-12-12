import Std

namespace CanonLaw.LocalJudgments

/-- Unknown is not a negative adjudication. Evidence status is separate from
    the truth of a proposition in a fully classified legal case. -/
inductive Evidence where
  | establishedTrue | establishedFalse | unknown
  deriving Repr, DecidableEq

/-- Strong Kleene conjunction: a decisive false condition blocks a gate even
    with missing evidence; an unknown positive antecedent never establishes it. -/
def both : Evidence → Evidence → Evidence
  | .establishedFalse, _ => .establishedFalse
  | _, .establishedFalse => .establishedFalse
  | .establishedTrue, .establishedTrue => .establishedTrue
  | _, _ => .unknown

def negate : Evidence → Evidence
  | .establishedTrue => .establishedFalse
  | .establishedFalse => .establishedTrue
  | .unknown => .unknown

def either (a b : Evidence) : Evidence := negate (both (negate a) (negate b))

theorem conjunction_true_requires_both (a b : Evidence)
    (h : both a b = .establishedTrue) :
    a = .establishedTrue ∧ b = .establishedTrue := by
  cases a <;> cases b <;> simp [both] at h ⊢

theorem unknown_exception_blocks_positive_guarantee (a : Evidence) :
    both a (negate .unknown) ≠ .establishedTrue := by
  cases a <;> decide

/-- Two separate adjudications; no false assumption that validity entails
    liceity or that illicit acts are necessarily invalid. -/
structure ActJudgment where
  validity : Evidence
  liceity : Evidence
  deriving Repr, DecidableEq

end CanonLaw.LocalJudgments
