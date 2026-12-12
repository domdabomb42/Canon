import CanonLaw.BookI.Canon111
import CanonLaw.BookI.Canon112
import CanonLaw.BookI.Canon119
import CanonLaw.BookI.Canon124
import CanonLaw.BookI.Canon125
import CanonLaw.BookI.Canon126
import CanonLaw.BookI.Canon127
import CanonLaw.BookI.Canon135
import CanonLaw.BookI.Canon137
import CanonLaw.BookI.Canon144
import CanonLaw.BookI.Canon149
import CanonLaw.BookI.Canon153
import CanonLaw.BookI.Canon166
import CanonLaw.BookI.Canon171
import CanonLaw.BookI.Canon178
import CanonLaw.BookI.Canon179
import CanonLaw.BookI.Canon182
import CanonLaw.BookI.Canon189
import CanonLaw.BookI.Canon194
import CanonLaw.BookI.Canon198
import CanonLaw.BookI.Canon199

namespace CanonLaw.Review.OfficeAndCapacity
open CanonLaw.BookI

/-- Numerical model of the c.119 default majority, distinct from exceptional
    ballot routes. Counts are coherent and no alternative law/statute applies. -/
def absoluteMajority (yes total : Nat) : Bool :=
  decide (yes ≤ total ∧ total > 0 ∧ 2 * yes > total)

def defaultInitialBallot (convoked present yes : Nat) : Bool :=
  absoluteMajority present convoked && absoluteMajority yes present

theorem exactly_half_not_absolute_majority (n : Nat) :
    absoluteMajority n (2 * n) = false := by
  simp [absoluteMajority]

theorem majority_of_votes_without_quorum_insufficient :
    defaultInitialBallot 10 5 5 = false := by decide

theorem majority_of_present_not_majority_of_all :
    defaultInitialBallot 10 6 4 = true := by decide

/-- c.166 omission threshold with the all-present exception. Distinct from
    individual rescission, which needs a qualifying timely challenge. -/
def omissionNullity (electors overlooked : Nat) (allOverlookedPresent : Bool) : Bool :=
  decide (overlooked ≤ electors ∧ electors > 0 ∧ 3 * overlooked > electors) &&
    !allOverlookedPresent

theorem exactly_one_third_not_null_on_this_ground (n : Nat) (b : Bool) :
    omissionNullity (3 * n) n b = false := by
  simp [omissionNullity]

theorem all_overlooked_present_defeats_omission_nullity (e o : Nat) :
    omissionNullity e o true = false := by
  simp [omissionNullity]

theorem omission_can_require_rescission_without_nullity :
    omissionNullity 12 1 false = false ∧
    Canon166.rescissionDuty true true true true = true := by decide

/-- c.171: invalid ballots and the election itself are distinct legal objects.
    `validVotes` is the adjudicated count after removal of all invalid ballots. -/
def decisiveExcludedVote (hadDisqualifiedVote : Bool) (validVotes required : Nat) : Bool :=
  hadDisqualifiedVote && decide (validVotes < required)

theorem disqualified_vote_does_not_necessarily_nullify_election :
    Canon171.voteNullity true false false false = true ∧
    decisiveExcludedVote true 5 5 = false := by decide

theorem subtraction_can_be_decisive : decisiveExcludedVote true 4 5 = true := by decide

/-- cc.178–179: distinguish a right to the office from full legal possession.
    Inputs assume a lawful election; unrelated provision defects are outside scope. -/
inductive OfficeTitle where
  | none | rightToOffice | fullOffice | governedByOtherLaw
  deriving DecidableEq, Repr

def electionTitle (accepted confirmationRequired timelyRightRetained
    confirmationNotified contraryLaw : Bool) : OfficeTitle :=
  if !accepted then .none
  else if !confirmationRequired then .fullOffice
  else if !timelyRightRetained then .none
  else if !confirmationNotified then .rightToOffice
  else if contraryLaw then .governedByOtherLaw
  else .fullOffice

theorem acceptance_without_confirmation_not_full_office (b : Bool) :
    electionTitle true true true false b = .rightToOffice := rfl

theorem pending_confirmation_and_administration_nullity :
    electionTitle true true true false false = .rightToOffice ∧
    Canon179.preConfirmationActsNull true true true = true := by decide

theorem required_confirmation_notice_changes_title :
    electionTitle true true true true false = .fullOffice := rfl

/-- c.182: the statutory exception to losing the group's election right is
    not an exception to nullity of the untimely postulation itself. -/
theorem late_postulation_may_leave_electors_right :
    Canon182.untimelyTransmissionNull true true false = true ∧
    Canon182.electorsLoseRight true true false = false := by decide

/-- c.194: removal by law and enforcement are separate. For a single ground,
    defection and attempted marriage need the competent declaration. -/
inductive RemovalGround where
  | clericalStateLoss | publicDefection | attemptedMarriage | noEstablishedGround
  deriving DecidableEq, Repr

def removedByLaw (g : RemovalGround) : Bool := decide (g ≠ .noEstablishedGround)
def enforceableRemoval (g : RemovalGround) (declared : Bool) : Bool :=
  match g with
  | .clericalStateLoss => true
  | .publicDefection | .attemptedMarriage => declared
  | .noEstablishedGround => false

theorem enforceability_requires_removal_ground (g : RemovalGround) (d : Bool)
    (h : enforceableRemoval g d = true) : removedByLaw g = true := by
  cases g <;> cases d <;> simp [enforceableRemoval, removedByLaw] at h ⊢

theorem removal_can_exist_before_enforcement :
    removedByLaw .publicDefection = true ∧
    enforceableRemoval .publicDefection false = false := by decide

/-- c.112 §3: an alternate rescript can replace the ordinary form, but it
    cannot manufacture a substantive transfer route or dispense unrelated norms. -/
def transferLocalEffect (route authorized : Bool) (witnesses : Nat)
    (alternative alternativeMet : Bool) : Bool :=
  route && Canon112.transferFormGate authorized witnesses alternative alternativeMet

theorem ordinary_declaration_without_route_insufficient :
    transferLocalEffect false true 2 false false = false := by decide

theorem one_witness_not_ordinary_form :
    transferLocalEffect true true 1 false false = false := by decide

theorem rescript_alternative_not_assumed_satisfied :
    transferLocalEffect true true 2 true false = false := by decide

theorem alternate_rescript_can_supply_different_form :
    transferLocalEffect true false 0 true true = true := by decide

end CanonLaw.Review.OfficeAndCapacity
