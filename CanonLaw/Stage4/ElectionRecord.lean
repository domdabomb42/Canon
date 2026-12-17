import CanonLaw.Stage4.ElectionBasics

/-! C.173 §§2 and 4, local witness in
`data/processed/reconciled-candidate-inventory.json`. Tally and archive
records are tied to the same election and its designated tellers. -/
namespace CanonLaw.Stage4.ElectionRecord

open CanonLaw.Ontology
open CanonLaw.Stage4.ElectionBasics

structure TallyProcedureCase where
  tellers : TellersCase
  tally : ElectionTally
  sameElection : tally.election = tellers.election
  presider : PhysicalPersonId
  collectedBy : PhysicalPersonId → ActId → Prop
  examinedInPresenceOf : PhysicalPersonId → Prop
  countedBy : PhysicalPersonId → ActId → Prop
  assessedCorrespondence : Bool
  ballotChoice : ActId → PhysicalPersonId
  announcedCount : PhysicalPersonId → Nat
  openlyAnnounced : PhysicalPersonId → Prop
  candidates : List PhysicalPersonId
  distinctCandidates : candidates.Nodup

def ActualVoteCount (c : TallyProcedureCase)
    (candidate : PhysicalPersonId) : Nat :=
  (c.tally.ballots.filter (fun b => c.ballotChoice b = candidate)).length

def TellerDutyByCanon173p2 (c : TallyProcedureCase) : Prop :=
  Canon173TellersReady c.tellers ∧
  (∀ ballot, ballot ∈ c.tally.ballots →
    ∃ teller, teller ∈ c.tellers.tellers ∧
      c.collectedBy teller ballot ∧ c.countedBy teller ballot) ∧
  c.examinedInPresenceOf c.presider ∧
  c.assessedCorrespondence =
    decide (c.tally.ballots.length = c.tally.election.electors) ∧
  (∀ candidate, candidate ∈ c.candidates →
    c.openlyAnnounced candidate ∧
      c.announcedCount candidate = ActualVoteCount c candidate)

theorem mismatched_ballot_count_must_be_recorded_as_mismatch
    (c : TallyProcedureCase)
    (mismatch : c.tally.ballots.length ≠ c.tally.election.electors)
    (duty : TellerDutyByCanon173p2 c) :
    c.assessedCorrespondence = false := by
  simpa [mismatch] using duty.2.2.2.1

theorem announced_count_must_equal_actual_count
    (c : TallyProcedureCase) (candidate : PhysicalPersonId)
    (listed : candidate ∈ c.candidates)
    (duty : TellerDutyByCanon173p2 c) :
    c.announcedCount candidate = ActualVoteCount c candidate :=
  (duty.2.2.2.2 candidate listed).2

structure ElectionRecordCase where
  tellers : TellersCase
  secretary : PhysicalPersonId
  presider : PhysicalPersonId
  archive : InstitutionId
  archiveOfCollege : archive = tellers.election.college
  electionActs : List ActId
  accuratelyTranscribed : ActId → Prop
  transcribedBy : ActId → PhysicalPersonId → Prop
  signedBy : ActId → PhysicalPersonId → Prop
  preservedIn : ActId → InstitutionId → Prop

def ElectionArchiveDutyByCanon173p4 (c : ElectionRecordCase) : Prop :=
  ∀ act, act ∈ c.electionActs →
    c.accuratelyTranscribed act ∧
    c.transcribedBy act c.secretary ∧
    c.signedBy act c.secretary ∧
    c.signedBy act c.presider ∧
    (∀ teller, teller ∈ c.tellers.tellers → c.signedBy act teller) ∧
    c.preservedIn act c.archive

theorem unsigned_teller_record_violates_canon173_archive_duty
    (c : ElectionRecordCase) (act : ActId)
    (recorded : act ∈ c.electionActs)
    (teller : PhysicalPersonId) (designated : teller ∈ c.tellers.tellers)
    (unsigned : ¬ c.signedBy act teller) :
    ¬ ElectionArchiveDutyByCanon173p4 c := by
  intro duty
  exact unsigned ((duty act recorded).2.2.2.2.1 teller designated)

theorem unarchived_act_violates_canon173_archive_duty
    (c : ElectionRecordCase) (act : ActId)
    (recorded : act ∈ c.electionActs)
    (missing : ¬ c.preservedIn act c.archive) :
    ¬ ElectionArchiveDutyByCanon173p4 c := by
  intro duty
  exact missing (duty act recorded).2.2.2.2.2

end CanonLaw.Stage4.ElectionRecord
