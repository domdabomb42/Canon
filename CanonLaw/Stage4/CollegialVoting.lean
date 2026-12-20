import CanonLaw.Stage4.CollegialAndJuridicActs
import CanonLaw.Sources.Identity

/-! C.119 opening clause and n.2, local witness in
`data/processed/reconciled-candidate-inventory.json`. The ballots are
indexed to the same duly convoked college. The election-specific procedure
of n.1 is separate. -/
namespace CanonLaw.Stage4.CollegialVoting

open CanonLaw.Ontology

structure CollegialMeeting where
  /-- A college or group of persons. Collective voting does not by itself
  establish juridic personality of the body. -/
  college : InstitutionId
  collegialAct : ActId
  isCollegialAct : InstitutionId → ActId → Prop
  membersToConvoke : List PhysicalPersonId
  distinctConvoked : membersToConvoke.Nodup
  present : List PhysicalPersonId
  distinctPresent : present.Nodup
  presentWereConvoked : ∀ p, p ∈ present → p ∈ membersToConvoke
  chair : PhysicalPersonId
  chairPresent : chair ∈ present
  applicableLawOrStatute : WitnessId → InstitutionId → ActId → Prop
  explicitlyChangesVotingRule : WitnessId → InstitutionId → ActId → Prop
  contrarySurveyComplete : Prop

def DefaultCanon119RuleApplies (m : CollegialMeeting) : Prop :=
  m.isCollegialAct m.college m.collegialAct ∧ m.contrarySurveyComplete ∧
    ¬ (∃ witness, m.applicableLawOrStatute witness m.college m.collegialAct ∧
      m.explicitlyChangesVotingRule witness m.college m.collegialAct)

def HasAbsoluteMajority (votes electorate : Nat) : Prop :=
  2 * votes > electorate

def QuorumByCanon119 (m : CollegialMeeting) : Prop :=
  HasAbsoluteMajority m.present.length m.membersToConvoke.length

theorem exactly_half_present_is_not_canon119_quorum
    (m : CollegialMeeting)
    (half : 2 * m.present.length = m.membersToConvoke.length) :
    ¬ QuorumByCanon119 m := by
  intro quorum
  change 2 * m.present.length > m.membersToConvoke.length at quorum
  rw [← half] at quorum
  exact (Nat.lt_irrefl _) quorum

theorem identified_contrary_rule_blocks_canon119_default
    (m : CollegialMeeting) (witness : WitnessId)
    (applicable : m.applicableLawOrStatute witness m.college m.collegialAct)
    (changes : m.explicitlyChangesVotingRule witness m.college m.collegialAct) :
    ¬ DefaultCanon119RuleApplies m := by
  intro default
  exact default.2.2 ⟨witness, applicable, changes⟩

structure AffairBallot where
  yesVotes : List PhysicalPersonId
  noVotes : List PhysicalPersonId
  yesDistinct : yesVotes.Nodup
  noDistinct : noVotes.Nodup

inductive TwoScrutiniesTieReading where
  | bothTied
  | secondTiedAfterIndecisiveFirst
  deriving DecidableEq

structure OtherAffairCase where
  meeting : CollegialMeeting
  first : AffairBallot
  second : AffairBallot
  tieReading : TwoScrutiniesTieReading
  scrutinyHeld : ActId → Nat → AffairBallot → Prop
  firstHeld : scrutinyHeld meeting.collegialAct 1 first
  yesPresent : ∀ ballot : AffairBallot, ballot = first ∨ ballot = second →
    ∀ p, p ∈ ballot.yesVotes → p ∈ meeting.present
  noPresent : ∀ ballot : AffairBallot, ballot = first ∨ ballot = second →
    ∀ p, p ∈ ballot.noVotes → p ∈ meeting.present
  noDoubleVote : ∀ ballot : AffairBallot, ballot = first ∨ ballot = second →
    ∀ p, p ∈ ballot.yesVotes → p ∉ ballot.noVotes
  presidesOver : PhysicalPersonId → InstitutionId → ActId → Prop
  chairTieBreak : ActId
  tieBreakFor : ActId → ActId → Prop
  chairVotesYes : ActId → PhysicalPersonId → Prop
  chairVotesNo : ActId → PhysicalPersonId → Prop
  chairChoiceExclusive : ¬ (chairVotesYes chairTieBreak meeting.chair ∧
    chairVotesNo chairTieBreak meeting.chair)

def TwoEqualBallots (c : OtherAffairCase) : Prop :=
  ((c.tieReading = .bothTied ∧ c.first.yesVotes.length = c.first.noVotes.length) ∨
    (c.tieReading = .secondTiedAfterIndecisiveFirst ∧
      ¬ HasAbsoluteMajority c.first.yesVotes.length c.meeting.present.length ∧
      ¬ HasAbsoluteMajority c.first.noVotes.length c.meeting.present.length)) ∧
    c.second.yesVotes.length = c.second.noVotes.length ∧
    c.scrutinyHeld c.meeting.collegialAct 2 c.second

/-- The chair's permission to break the tie exists even without exercise. -/
def MayBreakTieByCanon119n2 (c : OtherAffairCase) : Prop :=
  DefaultCanon119RuleApplies c.meeting ∧ QuorumByCanon119 c.meeting ∧
  TwoEqualBallots c ∧
  c.presidesOver c.meeting.chair c.meeting.college c.meeting.collegialAct

inductive DecisionByCanon119n2 (c : OtherAffairCase) : Bool → Prop where
  | absoluteMajority :
      DefaultCanon119RuleApplies c.meeting →
      QuorumByCanon119 c.meeting →
      HasAbsoluteMajority c.first.yesVotes.length c.meeting.present.length →
      DecisionByCanon119n2 c true
  | secondBallotMajority :
      DefaultCanon119RuleApplies c.meeting →
      QuorumByCanon119 c.meeting →
      (¬ HasAbsoluteMajority c.first.yesVotes.length c.meeting.present.length) →
      c.scrutinyHeld c.meeting.collegialAct 2 c.second →
      HasAbsoluteMajority c.second.yesVotes.length c.meeting.present.length →
      DecisionByCanon119n2 c true
  | chairApprovesTie :
      MayBreakTieByCanon119n2 c →
      c.tieBreakFor c.chairTieBreak c.meeting.collegialAct →
      c.chairVotesYes c.chairTieBreak c.meeting.chair →
      DecisionByCanon119n2 c true
  | chairRejectsTie :
      MayBreakTieByCanon119n2 c →
      c.tieBreakFor c.chairTieBreak c.meeting.collegialAct →
      c.chairVotesNo c.chairTieBreak c.meeting.chair →
      DecisionByCanon119n2 c false

theorem majority_of_present_with_quorum_approves_affair
    (c : OtherAffairCase)
    (default : DefaultCanon119RuleApplies c.meeting)
    (quorum : QuorumByCanon119 c.meeting)
    (yesMajority : HasAbsoluteMajority c.first.yesVotes.length
      c.meeting.present.length) :
    DecisionByCanon119n2 c true :=
  .absoluteMajority default quorum yesMajority

theorem two_equal_ballots_allow_chair_to_break_tie
    (c : OtherAffairCase)
    (default : DefaultCanon119RuleApplies c.meeting)
    (quorum : QuorumByCanon119 c.meeting)
    (tied : TwoEqualBallots c)
    (presides : c.presidesOver c.meeting.chair c.meeting.college c.meeting.collegialAct)
    (linked : c.tieBreakFor c.chairTieBreak c.meeting.collegialAct)
    (chairYes : c.chairVotesYes c.chairTieBreak c.meeting.chair) :
    DecisionByCanon119n2 c true :=
  .chairApprovesTie ⟨default, quorum, tied, presides⟩ linked chairYes

theorem no_quorum_blocks_canon119_affair_decision
    (c : OtherAffairCase) (noQuorum : ¬ QuorumByCanon119 c.meeting)
    (outcome : Bool) :
    ¬ DecisionByCanon119n2 c outcome := by
  intro decision
  cases decision with
  | absoluteMajority _ quorum _ => exact noQuorum quorum
  | secondBallotMajority _ quorum _ _ _ => exact noQuorum quorum
  | chairApprovesTie permission _ _ => exact noQuorum permission.2.1
  | chairRejectsTie permission _ _ => exact noQuorum permission.2.1

/-- An election ballot records each actual voter and named candidate.
The vote count is derived from the ballot list, never supplied independently. -/
structure ElectionBallot (meeting : CollegialMeeting)
    (candidates : List PhysicalPersonId) where
  votes : List (PhysicalPersonId × PhysicalPersonId)
  votersDistinct : (votes.map Prod.fst).Nodup
  votersPresent : ∀ pair, pair ∈ votes → pair.1 ∈ meeting.present
  candidatesListed : ∀ pair, pair ∈ votes → pair.2 ∈ candidates

def ElectionBallot.votesFor {m : CollegialMeeting}
    {candidates : List PhysicalPersonId}
    (b : ElectionBallot m candidates) (candidate : PhysicalPersonId) : Nat :=
  (b.votes.map Prod.snd).count candidate

structure ElectionCase where
  meeting : CollegialMeeting
  /-- Identity of the election to which the three recorded rounds belong. -/
  eventId : EventId
  electionOf : EventId → ActId → Prop
  identifiedElection : electionOf eventId meeting.collegialAct
  candidates : List PhysicalPersonId
  distinctCandidates : candidates.Nodup
  first : ElectionBallot meeting candidates
  second : ElectionBallot meeting candidates
  third : ElectionBallot meeting candidates
  scrutinyHeld : EventId → Nat → List (PhysicalPersonId × PhysicalPersonId) → Prop
  firstHeld : scrutinyHeld eventId 1 first.votes
  birthInstant : PhysicalPersonId → Instant
  bornAt : PhysicalPersonId → Instant → Prop
  birthFunctional : ∀ p t, bornAt p t → t = birthInstant p

def Indecisive (c : ElectionCase)
    (ballot : ElectionBallot c.meeting c.candidates) : Prop :=
  ∀ candidate, candidate ∈ c.candidates →
    ¬ HasAbsoluteMajority (ballot.votesFor candidate) c.meeting.present.length

/-- Vote total ranks first; for equal totals, earlier birth instant gives
the older candidate precedence. A selected pair must outrank every other
listed candidate under that rule. -/
def BetterRank (c : ElectionCase)
    (a b : PhysicalPersonId) : Prop :=
  c.second.votesFor b < c.second.votesFor a ∨
  (c.second.votesFor a = c.second.votesFor b ∧
    c.bornAt a (c.birthInstant a) ∧ c.bornAt b (c.birthInstant b) ∧
    (c.birthInstant a).tick < (c.birthInstant b).tick)

/-- The witness supplies age seniority but no precedence between candidates
with equal vote totals and equal birth instants. The relation deliberately
leaves that boundary without a ranking result. -/
theorem equal_votes_and_equal_birth_instants_give_no_seniority
    (c : ElectionCase) (a b : PhysicalPersonId)
    (votes : c.second.votesFor a = c.second.votesFor b)
    (birth : c.birthInstant a = c.birthInstant b) :
    ¬ BetterRank c a b := by
  intro rank
  rcases rank with more | ⟨_, _, _, older⟩
  · rw [votes] at more
    exact (Nat.lt_irrefl _) more
  · rw [birth] at older
    exact (Nat.lt_irrefl _) older

def TopTwoAfterTwoBallots (c : ElectionCase)
    (a b : PhysicalPersonId) : Prop :=
  a ∈ c.candidates ∧ b ∈ c.candidates ∧ a ≠ b ∧
  (∀ other, other ∈ c.candidates → other ≠ a → other ≠ b →
    BetterRank c a other ∧ BetterRank c b other) ∧
  (∀ pair, pair ∈ c.third.votes → pair.2 = a ∨ pair.2 = b)

inductive ElectedByCanon119n1 (c : ElectionCase) :
    PhysicalPersonId → Prop where
  | firstMajority (winner : PhysicalPersonId) :
      DefaultCanon119RuleApplies c.meeting →
      QuorumByCanon119 c.meeting →
      winner ∈ c.candidates →
      HasAbsoluteMajority (c.first.votesFor winner) c.meeting.present.length →
      ElectedByCanon119n1 c winner
  | secondMajority (winner : PhysicalPersonId) :
      DefaultCanon119RuleApplies c.meeting →
      QuorumByCanon119 c.meeting →
      Indecisive c c.first →
      c.scrutinyHeld c.eventId 2 c.second.votes →
      winner ∈ c.candidates →
      HasAbsoluteMajority (c.second.votesFor winner) c.meeting.present.length →
      ElectedByCanon119n1 c winner
  | thirdHigher (winner loser : PhysicalPersonId) :
      DefaultCanon119RuleApplies c.meeting →
      QuorumByCanon119 c.meeting →
      Indecisive c c.first → Indecisive c c.second →
      c.scrutinyHeld c.eventId 2 c.second.votes →
      c.scrutinyHeld c.eventId 3 c.third.votes →
      TopTwoAfterTwoBallots c winner loser →
      c.third.votesFor loser < c.third.votesFor winner →
      ElectedByCanon119n1 c winner
  | thirdTieOlder (older younger : PhysicalPersonId) :
      DefaultCanon119RuleApplies c.meeting →
      QuorumByCanon119 c.meeting →
      Indecisive c c.first → Indecisive c c.second →
      c.scrutinyHeld c.eventId 2 c.second.votes →
      c.scrutinyHeld c.eventId 3 c.third.votes →
      TopTwoAfterTwoBallots c older younger →
      c.third.votesFor older = c.third.votesFor younger →
      c.bornAt older (c.birthInstant older) →
      c.bornAt younger (c.birthInstant younger) →
      (c.birthInstant older).tick < (c.birthInstant younger).tick →
      ElectedByCanon119n1 c older

theorem first_ballot_absolute_majority_elects_candidate
    (c : ElectionCase) (winner : PhysicalPersonId)
    (default : DefaultCanon119RuleApplies c.meeting)
    (quorum : QuorumByCanon119 c.meeting)
    (candidate : winner ∈ c.candidates)
    (majority : HasAbsoluteMajority
      (c.first.votesFor winner) c.meeting.present.length) :
    ElectedByCanon119n1 c winner :=
  .firstMajority winner default quorum candidate majority

/-- Authentic interpretation, AAS 82 (1990) 845, answers negatively to
requiring an absolute majority at the third scrutiny and positively to
relative majority apart from equality. This theorem exposes that existing
third-scrutiny route; applying the historical instrument to a concrete
case requires separate temporal applicability assessment. -/
theorem third_ballot_relative_majority_elects_candidate
    (c : ElectionCase) (winner loser : PhysicalPersonId)
    (default : DefaultCanon119RuleApplies c.meeting)
    (quorum : QuorumByCanon119 c.meeting)
    (firstIndecisive : Indecisive c c.first)
    (secondIndecisive : Indecisive c c.second)
    (secondHeld : c.scrutinyHeld c.eventId 2 c.second.votes)
    (thirdHeld : c.scrutinyHeld c.eventId 3 c.third.votes)
    (finalists : TopTwoAfterTwoBallots c winner loser)
    (relative : c.third.votesFor loser < c.third.votesFor winner) :
    ElectedByCanon119n1 c winner :=
  .thirdHigher winner loser default quorum firstIndecisive
    secondIndecisive secondHeld thirdHeld finalists relative

theorem third_ballot_tie_elects_older_finalist
    (c : ElectionCase) (older younger : PhysicalPersonId)
    (default : DefaultCanon119RuleApplies c.meeting)
    (quorum : QuorumByCanon119 c.meeting)
    (firstIndecisive : Indecisive c c.first)
    (secondIndecisive : Indecisive c c.second)
    (secondHeld : c.scrutinyHeld c.eventId 2 c.second.votes)
    (thirdHeld : c.scrutinyHeld c.eventId 3 c.third.votes)
    (finalists : TopTwoAfterTwoBallots c older younger)
    (tied : c.third.votesFor older = c.third.votesFor younger)
    (olderBirth : c.bornAt older (c.birthInstant older))
    (youngerBirth : c.bornAt younger (c.birthInstant younger))
    (olderByBirth : (c.birthInstant older).tick <
      (c.birthInstant younger).tick) :
    ElectedByCanon119n1 c older :=
  .thirdTieOlder older younger default quorum firstIndecisive
    secondIndecisive secondHeld thirdHeld finalists tied olderBirth youngerBirth olderByBirth

theorem no_quorum_blocks_all_canon119_election_routes
    (c : ElectionCase) (noQuorum : ¬ QuorumByCanon119 c.meeting)
    (candidate : PhysicalPersonId) :
    ¬ ElectedByCanon119n1 c candidate := by
  intro elected
  cases elected with
  | firstMajority _ quorum _ _ => exact noQuorum quorum
  | secondMajority _ quorum _ _ _ _ => exact noQuorum quorum
  | thirdHigher _ _ quorum _ _ _ _ _ _ => exact noQuorum quorum
  | thirdTieOlder _ _ quorum _ _ _ _ _ _ _ _ _ => exact noQuorum quorum

theorem elected_person_is_listed_candidate
    (c : ElectionCase) (winner : PhysicalPersonId)
    (elected : ElectedByCanon119n1 c winner) :
    winner ∈ c.candidates := by
  cases elected with
  | firstMajority _ _ candidate _ => exact candidate
  | secondMajority _ _ _ _ candidate _ => exact candidate
  | thirdHigher _ _ _ _ _ _ _ finalists _ => exact finalists.1
  | thirdTieOlder _ _ _ _ _ _ _ finalists _ _ _ _ => exact finalists.1

end CanonLaw.Stage4.CollegialVoting
