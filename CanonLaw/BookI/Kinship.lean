import Std

namespace CanonLaw.BookI.Kinship

/-- A supplied genealogical line. Each branch lists the persons after the common
ancestor, in descent order. Establishing the genealogy is an input to counting. -/
inductive Line (Person : Type) where
  | direct (first : Person) (rest : List Person)
  | collateral (leftFirst : Person) (leftRest : List Person)
      (rightFirst : Person) (rightRest : List Person)

inductive LineKind where
  | direct | collateral
  deriving DecidableEq

/-- Canon 108 §§1–3. Nonempty branches exclude the common ancestor. -/
def measure {P : Type} : Line P → LineKind × Nat
  | .direct _ tail => (.direct, tail.length + 1)
  | .collateral _ left _ right => (.collateral, (left.length + 1) + (right.length + 1))

theorem collateral_symmetric {P : Type} (a b : P) (xs ys : List P) :
    measure (.collateral a xs b ys) = measure (.collateral b ys a xs) := by
  simp [measure, Nat.add_comm]

theorem direct_extra_generation {P : Type} (a child : P) (xs : List P) :
    (measure (.direct a (xs ++ [child]))).2 = (measure (.direct a xs)).2 + 1 := by
  simp [measure]

theorem siblings_second_degree {P : Type} (a b : P) :
    measure (.collateral a [] b []) = (.collateral, 2) := rfl

theorem first_cousins_fourth_degree {P : Type} (a b x y : P) :
    measure (.collateral a [x] b [y]) = (.collateral, 4) := rfl

/-- Canon 109. Marriage validity and blood relationship in a given line and
degree are supplied. The ordering of spouses in Married is husband, wife. -/
def affinity {P : Type} (Married : P → P → Prop)
    (Blood : P → P → LineKind → Nat → Prop) (person relative : P)
    (line : LineKind) (degree : Nat) : Prop :=
  ∃ spouse, (Married person spouse ∨ Married spouse person) ∧ Blood spouse relative line degree

theorem wife_kindred {P : Type} (M : P → P → Prop) (B : P → P → LineKind → Nat → Prop)
    {husband wife relative : P} {line : LineKind} {degree : Nat}
    (marriage : M husband wife) (kin : B wife relative line degree) :
    affinity M B husband relative line degree :=
  ⟨wife, Or.inl marriage, kin⟩

theorem husband_kindred {P : Type} (M : P → P → Prop) (B : P → P → LineKind → Nat → Prop)
    {husband wife relative : P} {line : LineKind} {degree : Nat}
    (marriage : M husband wife) (kin : B husband relative line degree) :
    affinity M B wife relative line degree :=
  ⟨husband, Or.inr marriage, kin⟩

end CanonLaw.BookI.Kinship
