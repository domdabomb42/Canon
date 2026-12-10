import CanonLaw.Core.Types

namespace CanonLaw.BookI.Preliminary

/-- Canon 97 §1, Latin: "Persona quae duodevigesimum aetatis annum explevit, maior est; infra hanc aetatem, minor."
English: a person who has completed the eighteenth year has reached majority.
This models the explicit age threshold only, using completed years as input. -/
def isMajor (completedYears : Nat) : Prop := 18 ≤ completedYears

def isMinor (completedYears : Nat) : Prop := completedYears < 18

theorem major_iff_not_minor (completedYears : Nat) :
    isMajor completedYears ↔ ¬ isMinor completedYears := by
  simp [isMajor, isMinor, Nat.not_lt]

/-- Canon 97 §2 calls a minor below seven an infant. The minor qualification
is retained rather than broadening the definition to all persons. -/
def isInfant (completedYears : Nat) : Prop :=
  isMinor completedYears ∧ completedYears < 7

end CanonLaw.BookI.Preliminary
