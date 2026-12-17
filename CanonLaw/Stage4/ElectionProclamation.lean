import CanonLaw.Stage4.CollegialVoting
import CanonLaw.Core.Coherence

/-! C.176, local witness in
`data/processed/reconciled-candidate-inventory.json`. The default election
result is the existing c.119 n.1 ballot result for the same college.
Proclamation by that college's chair is a distinct obligation. -/
namespace CanonLaw.Stage4.ElectionProclamation

open CanonLaw.Ontology
open CanonLaw.Stage4.CollegialVoting

structure ProclamationCase where
  election : ElectionCase
  facts : CoherentFacts
  proclamation : Act
  occurred : actCoherent facts proclamation
  chairActs : facts.facts.participant proclamation.id
    (.physical election.meeting.chair) .actor
  announces : ActId → PhysicalPersonId → InstitutionId → Prop

def ElectedByCanon176 (c : ProclamationCase)
    (winner : PhysicalPersonId) : Prop :=
  ElectedByCanon119n1 c.election winner

def ProclamationDutySatisfiedByCanon176 (c : ProclamationCase)
    (winner : PhysicalPersonId) : Prop :=
  ElectedByCanon176 c winner ∧
  c.announces c.proclamation.id winner c.election.meeting.college

theorem first_ballot_winner_is_canon176_winner
    (c : ProclamationCase) (winner : PhysicalPersonId)
    (default : DefaultCanon119RuleApplies c.election.meeting)
    (quorum : QuorumByCanon119 c.election.meeting)
    (candidate : winner ∈ c.election.candidates)
    (majority : HasAbsoluteMajority
      (c.election.first.votesFor winner) c.election.meeting.present.length) :
    ElectedByCanon176 c winner :=
  .firstMajority winner default quorum candidate majority

theorem announcement_of_other_candidate_does_not_satisfy_winner_duty
    (c : ProclamationCase) (winner : PhysicalPersonId)
    (noAnnouncement :
      ¬ c.announces c.proclamation.id winner c.election.meeting.college) :
    ¬ ProclamationDutySatisfiedByCanon176 c winner :=
  fun duty => noAnnouncement duty.2

theorem no_quorum_blocks_canon176_default_result
    (c : ProclamationCase) (winner : PhysicalPersonId)
    (noQuorum : ¬ QuorumByCanon119 c.election.meeting) :
    ¬ ElectedByCanon176 c winner :=
  no_quorum_blocks_all_canon119_election_routes c.election noQuorum winner

end CanonLaw.Stage4.ElectionProclamation
