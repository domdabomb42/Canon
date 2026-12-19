import CanonLaw.Stage4.CollegialVoting

/-! Concrete arithmetic certificates for the supported finite Book I
majority boundary. These certify the arithmetic proposition only. -/

example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 1 3 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 2 3 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 1 2 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 2 2 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
