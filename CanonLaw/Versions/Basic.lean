import Std

namespace CanonLaw.Versions

/-- A recorded provision version. Days are ordered ordinal inputs supplied by the
source pipeline; this type does not compute canonical time or assert legal force.
`supersedes` contains the validated transitive closure of explicit source links. -/
structure Version where
  key : String
  provision : String
  effectiveDay : Option Nat
  supersedes : List String
  deriving Repr, DecidableEq

def eligible (version : Version) (day : Nat) : Bool :=
  match version.effectiveDay with
  | none => false
  | some start => decide (start ≤ day)

def hasUnknownDate (history : List Version) (provision : String) : Bool :=
  history.any fun version => version.provision == provision && version.effectiveDay.isNone

def superseded (history : List Version) (day : Nat) (version : Version) : Bool :=
  history.any fun later => later.provision == version.provision &&
    eligible later day && later.supersedes.contains version.key

def candidates (history : List Version) (provision : String) (day : Nat) : List Version :=
  history.filter fun version => version.provision == provision &&
    eligible version day && !superseded history day version

def unique? (values : List Version) : Option Version :=
  match values with
  | [version] => some version
  | _ => none

/-- Selection within recorded evidence. Unknown dates and competing surviving
versions cause abstention. A result carries no law-in-force assertion. -/
def select (history : List Version) (provision : String) (day : Nat) : Option Version :=
  if hasUnknownDate history provision then none else unique? (candidates history provision day)

theorem unique_spec (values : List Version) (version : Version) :
    unique? values = some version ↔ values = [version] := by
  cases values with
  | nil => simp [unique?]
  | cons first rest =>
    cases rest with
    | nil => simp [unique?]
    | cons second tail => simp [unique?]

theorem selection_spec (history : List Version) (provision : String) (day : Nat)
    (version : Version) :
    select history provision day = some version ↔
      hasUnknownDate history provision = false ∧ candidates history provision day = [version] := by
  cases h : hasUnknownDate history provision <;> simp [select, h, unique_spec]

theorem unknown_date_abstains (history : List Version) (provision : String) (day : Nat)
    (h : hasUnknownDate history provision = true) :
    select history provision day = none := by
  simp [select, h]

theorem selected_candidate (history : List Version) (provision : String) (day : Nat)
    (version : Version) (h : select history provision day = some version) :
    version ∈ candidates history provision day := by
  rw [(selection_spec history provision day version).mp h |>.2]
  simp

theorem selected_sound (history : List Version) (provision : String) (day : Nat)
    (version : Version) (h : select history provision day = some version) :
    version ∈ history ∧ version.provision = provision ∧ eligible version day = true ∧
      superseded history day version = false := by
  have member := selected_candidate history provision day version h
  simpa [candidates, Bool.and_eq_true, Bool.not_eq_true, and_assoc] using member

theorem selected_not_future (history : List Version) (provision : String) (day start : Nat)
    (version : Version) (h : select history provision day = some version)
    (dateEvidence : version.effectiveDay = some start) : start ≤ day := by
  have active := (selected_sound history provision day version h).2.2.1
  simpa [eligible, dateEvidence] using active

theorem selected_unique (history : List Version) (provision : String) (day : Nat)
    (first second : Version) (h1 : select history provision day = some first)
    (h2 : select history provision day = some second) : first = second := by
  rw [h1] at h2
  exact Option.some.inj h2

theorem competing_candidates_abstain (history : List Version) (provision : String) (day : Nat)
    (first second : Version) (h1 : first ∈ candidates history provision day)
    (h2 : second ∈ candidates history provision day) (different : first ≠ second) :
    select history provision day = none := by
  cases result : select history provision day with
  | none => rfl
  | some version =>
    have singleton := ((selection_spec history provision day version).mp result).2
    rw [singleton] at h1 h2
    simp only [List.mem_singleton] at h1 h2
    exact False.elim (different (h1.trans h2.symm))

end CanonLaw.Versions
