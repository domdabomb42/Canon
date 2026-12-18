import CanonLaw.Stage4.CollegialVoting

-- Generated finite arithmetic checks; no legal conclusion is asserted.
example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 0 1 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 1 1 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 1 2 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 2 2 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 1 3 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 2 3 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 2 4 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 3 4 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 2 5 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 3 5 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 3 6 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 4 6 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 3 7 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 4 7 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 4 8 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority 5 8 := by
  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority
  decide
example : ¬ (1 < 3 * 0) := by decide
example : 1 < 3 * 1 := by decide
example : ¬ (2 < 3 * 0) := by decide
example : 2 < 3 * 1 := by decide
example : ¬ (3 < 3 * 1) := by decide
example : 3 < 3 * 2 := by decide
example : ¬ (4 < 3 * 1) := by decide
example : 4 < 3 * 2 := by decide
example : ¬ (5 < 3 * 1) := by decide
example : 5 < 3 * 2 := by decide
example : ¬ (6 < 3 * 2) := by decide
example : 6 < 3 * 3 := by decide
example : ¬ (7 < 3 * 2) := by decide
example : 7 < 3 * 3 := by decide
example : ¬ (8 < 3 * 2) := by decide
example : 8 < 3 * 3 := by decide
