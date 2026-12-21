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
  resultEvent : EventId
  resultAt : Instant
  resultOccurred : facts.facts.eventOccurred resultEvent resultAt
  resultOfElection : EventId → EventId → InstitutionId → Prop
  identifiedResult : resultOfElection resultEvent election.eventId election.meeting.college
  applicableContraryLawOrStatute : WitnessId → InstitutionId → EventId → Instant → Prop
  contraryRuleSurveyComplete : Prop
  presidesOver : PhysicalPersonId → InstitutionId → Instant → Prop
  announces : ActId → EventId → PhysicalPersonId → InstitutionId → Prop

def DefaultProclamationRuleByCanon176 (c : ProclamationCase) : Prop :=
  c.contraryRuleSurveyComplete ∧ ¬ ∃ rule,
    c.applicableContraryLawOrStatute rule c.election.meeting.college c.election.eventId c.resultAt

def ElectedByCanon176 (c : ProclamationCase) (winner : PhysicalPersonId) : Prop :=
  DefaultProclamationRuleByCanon176 c ∧ ElectedByCanon119n1 c.election winner

/-- The legal election result supplies the duty to announce the winner. A
presider's actual proclamation is a separate performance, not a condition
which creates the legal result from a different candidate. -/
def ProclamationDutyByCanon176 (c : ProclamationCase) (winner presider : PhysicalPersonId) : Prop :=
  ElectedByCanon176 c winner ∧ c.presidesOver presider c.election.meeting.college c.resultAt

def ActualProclamationByCanon176 (c : ProclamationCase) (winner : PhysicalPersonId) : Prop :=
  ∃ act event time presider, c.facts.actEvent act = some event ∧ c.facts.facts.eventOccurred event time ∧
    c.facts.facts.participant act (.physical presider) .actor ∧
    c.presidesOver presider c.election.meeting.college time ∧
    c.announces act c.election.eventId winner c.election.meeting.college ∧ c.resultAt.tick ≤ time.tick

def ProclamationDutySatisfiedByCanon176 (c : ProclamationCase) (winner : PhysicalPersonId) : Prop :=
  ElectedByCanon176 c winner ∧ ActualProclamationByCanon176 c winner

theorem first_ballot_winner_is_canon176_winner (c : ProclamationCase) (winner : PhysicalPersonId)
    (outcomeRule : DefaultProclamationRuleByCanon176 c)
    (default : DefaultCanon119RuleApplies c.election.meeting)
    (quorum : QuorumByCanon119 c.election.meeting)
    (candidate : winner ∈ c.election.candidates)
    (majority : HasAbsoluteMajority (c.election.first.votesFor winner) c.election.meeting.present.length) :
    ElectedByCanon176 c winner := ⟨outcomeRule,.firstMajority winner default quorum candidate majority⟩

theorem announcement_of_other_candidate_does_not_satisfy_winner_duty (c : ProclamationCase) (winner : PhysicalPersonId)
    (noAnnouncement : ¬ ActualProclamationByCanon176 c winner) : ¬ ProclamationDutySatisfiedByCanon176 c winner :=
  fun duty => noAnnouncement duty.2

theorem no_quorum_blocks_canon176_default_result (c : ProclamationCase) (winner : PhysicalPersonId)
    (noQuorum : ¬ QuorumByCanon119 c.election.meeting) : ¬ ElectedByCanon176 c winner :=
  fun elected => no_quorum_blocks_all_canon119_election_routes c.election noQuorum winner elected.2

end CanonLaw.Stage4.ElectionProclamation
