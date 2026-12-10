import CanonLaw.BookI.Preliminary

namespace CanonLaw.Proofs.Scenarios

/-- Hypothetical completed-year inputs exercising the narrow canon 97 model. -/
example : CanonLaw.BookI.Preliminary.isMinor 17 := by
  simp [CanonLaw.BookI.Preliminary.isMinor]
example : CanonLaw.BookI.Preliminary.isMajor 18 := by
  simp [CanonLaw.BookI.Preliminary.isMajor]
example : ¬ CanonLaw.BookI.Preliminary.isInfant 7 := by
  simp [CanonLaw.BookI.Preliminary.isInfant]

end CanonLaw.Proofs.Scenarios
