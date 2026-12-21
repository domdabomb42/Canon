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
  presidesOver : PhysicalPersonId → EventId → Instant → Prop
  presentAtEvent : PhysicalPersonId → EventId → Prop
  collectsPaper : ActId → PhysicalPersonId → ActId → EventId → Prop
  examinesCorrespondence : ActId → PhysicalPersonId → EventId → Bool → Prop
  scrutinizesPaper : ActId → PhysicalPersonId → ActId → EventId → Option PhysicalPersonId → Prop
  examinedChoice : ActId → Option PhysicalPersonId
  announcedCount : PhysicalPersonId → Nat
  announcesPublicly : ActId → PhysicalPersonId → EventId → PhysicalPersonId → Nat → Prop
  candidates : List PhysicalPersonId
  distinctCandidates : candidates.Nodup
  everyCreditedPersonListed : ∀ ballot p, ballot ∈ tally.ballots → examinedChoice ballot = some p → p ∈ candidates
  assessedCorrespondence : Bool
  checkAt : Instant
  scrutinyBeforeCheck : tally.scrutinyAt.tick ≤ checkAt.tick
  countCompletedAt : Instant
  checkBeforeCountCompleted : checkAt.tick ≤ countCompletedAt.tick

def ActualVoteCount (c : TallyProcedureCase) (candidate : PhysicalPersonId) : Nat :=
  (c.tally.ballots.filter (fun b => c.examinedChoice b = some candidate)).length

def CreditedBallotPapers (c : TallyProcedureCase) : List ActId :=
  c.tally.ballots.filter (fun ballot => (c.examinedChoice ballot).isSome)

def TellerDutyByCanon173p2 (c : TallyProcedureCase) : Prop := Canon173TellersReady c.tellers

def ActualCollectionByCanon173p2 (c : TallyProcedureCase) (ballot : ActId) : Prop :=
  ∃ act event teller time, c.tellers.election.facts.actEvent act = some event ∧
    c.tellers.election.facts.facts.eventOccurred event time ∧
    teller ∈ c.tellers.tellers ∧
    c.tellers.election.facts.facts.participant act (.physical teller) .actor ∧
    c.collectsPaper act teller ballot c.tally.scrutiny ∧
    c.tally.scrutinyAt.tick ≤ time.tick ∧ time.tick ≤ c.checkAt.tick ∧
    ∃ receivedEvent receivedTime, c.tally.election.facts.actEvent ballot = some receivedEvent ∧
      c.tally.election.facts.facts.eventOccurred receivedEvent receivedTime ∧ receivedTime.tick ≤ time.tick

def ActualCorrespondenceExaminationByCanon173p2 (c : TallyProcedureCase) : Prop :=
  ∃ act event teller, c.tellers.election.facts.actEvent act = some event ∧
    c.tellers.election.facts.facts.eventOccurred event c.checkAt ∧
    teller ∈ c.tellers.tellers ∧ c.tellers.election.facts.facts.participant act (.physical teller) .actor ∧
    c.presidesOver c.presider c.tally.election.event.id c.checkAt ∧ c.presentAtEvent c.presider event ∧
    c.examinesCorrespondence act teller c.tally.scrutiny c.assessedCorrespondence ∧
    c.assessedCorrespondence = decide (c.tally.ballots.length = c.tally.participants.length)

def ActualPaperScrutinyByCanon173p2 (c : TallyProcedureCase) (ballot : ActId) : Prop :=
  ∃ act event teller time, c.tellers.election.facts.actEvent act = some event ∧
    c.tellers.election.facts.facts.eventOccurred event time ∧ teller ∈ c.tellers.tellers ∧
    c.tellers.election.facts.facts.participant act (.physical teller) .actor ∧
    c.scrutinizesPaper act teller ballot c.tally.scrutiny (c.examinedChoice ballot) ∧
    c.checkAt.tick ≤ time.tick ∧ time.tick ≤ c.countCompletedAt.tick

def ActualPublicAnnouncementByCanon173p2 (c : TallyProcedureCase) (candidate : PhysicalPersonId) : Prop :=
  ∃ act event teller time, c.tellers.election.facts.actEvent act = some event ∧
    c.tellers.election.facts.facts.eventOccurred event time ∧ teller ∈ c.tellers.tellers ∧
    c.tellers.election.facts.facts.participant act (.physical teller) .actor ∧
    c.announcesPublicly act teller c.tally.scrutiny candidate (c.announcedCount candidate) ∧
    c.countCompletedAt.tick ≤ time.tick ∧ c.announcedCount candidate = ActualVoteCount c candidate

def TellerDutyFulfilledByCanon173p2 (c : TallyProcedureCase) : Prop :=
  TellerDutyByCanon173p2 c ∧
  (∀ ballot, ballot ∈ c.tally.ballots → ActualCollectionByCanon173p2 c ballot) ∧
  ActualCorrespondenceExaminationByCanon173p2 c ∧
  (∀ ballot, ballot ∈ c.tally.ballots → ActualPaperScrutinyByCanon173p2 c ballot) ∧
  (∀ candidate, candidate ∈ c.candidates → ActualPublicAnnouncementByCanon173p2 c candidate)

theorem mismatched_ballot_count_must_be_recorded_as_mismatch
    (c : TallyProcedureCase) (mismatch : c.tally.ballots.length ≠ c.tally.participants.length)
    (fulfilled : TellerDutyFulfilledByCanon173p2 c) : c.assessedCorrespondence = false := by
  obtain ⟨act,event,teller,_,_,_,_,_,_,_,recorded⟩ := fulfilled.2.2.1
  simpa [mismatch] using recorded

theorem announced_count_must_equal_actual_count
    (c : TallyProcedureCase) (candidate : PhysicalPersonId) (listed : candidate ∈ c.candidates)
    (fulfilled : TellerDutyFulfilledByCanon173p2 c) : c.announcedCount candidate = ActualVoteCount c candidate := by
  obtain ⟨act,event,teller,time,_,_,_,_,_,_,exactCount⟩ := fulfilled.2.2.2.2 candidate listed
  exact exactCount

structure ElectionRecordCase where
  tellers : TellersCase
  secretary : PhysicalPersonId
  presider : PhysicalPersonId
  archive : InstitutionId
  archiveOfCollege : InstitutionId → InstitutionId → Prop
  secretaryAt : PhysicalPersonId → EventId → Instant → Prop
  electionPresider : PhysicalPersonId → EventId → Prop
  assessment : Instant
  electionActs : List ActId
  electionActsDistinct : electionActs.Nodup
  proceedingActOfElection : ActId → EventId → Prop
  electionActsExactly : ∀ act, act ∈ electionActs ↔ proceedingActOfElection act tellers.election.event.id ∧
    ∃ event time, tellers.election.facts.actEvent act = some event ∧
      tellers.election.facts.facts.eventOccurred event time ∧ time.tick ≤ assessment.tick
  /-- The instrument identifies the particular completed record content
  which is signed and preserved, rather than the original proceeding act. -/
  recordsAccurately : ActId → PhysicalPersonId → InstrumentId → ActId → EventId → Prop
  signsRecord : ActId → PhysicalPersonId → InstrumentId → Prop
  depositInArchive : ActId → InstrumentId → InstitutionId → Prop
  diligentlyPreservedIn : InstrumentId → InstitutionId → Instant → Prop

def ElectionArchiveDutyByCanon173p4 (c : ElectionRecordCase) (act : ActId) : Prop := act ∈ c.electionActs

def ActualAccurateTranscriptionByCanon173p4 (c : ElectionRecordCase) (act : ActId)
    (record : InstrumentId) (writtenAt : Instant) : Prop :=
  ∃ writing event sourceEvent sourceTime,
    c.tellers.election.facts.actEvent act = some sourceEvent ∧
    c.tellers.election.facts.facts.eventOccurred sourceEvent sourceTime ∧
    sourceTime.tick ≤ writtenAt.tick ∧
    c.tellers.election.facts.actEvent writing = some event ∧
    c.tellers.election.facts.facts.eventOccurred event writtenAt ∧
    c.tellers.election.facts.facts.participant writing (.physical c.secretary) .actor ∧
    c.secretaryAt c.secretary c.tellers.election.event.id writtenAt ∧
    c.recordsAccurately writing c.secretary record act c.tellers.election.event.id

def ActualSignatureByCanon173p4 (c : ElectionRecordCase) (record : InstrumentId)
    (person : PhysicalPersonId) (writtenAt archivedAt : Instant) : Prop :=
  ∃ signature event time, c.tellers.election.facts.actEvent signature = some event ∧
    c.tellers.election.facts.facts.eventOccurred event time ∧
    c.tellers.election.facts.facts.participant signature (.physical person) .actor ∧
    c.signsRecord signature person record ∧ writtenAt.tick ≤ time.tick ∧ time.tick ≤ archivedAt.tick

def ActualSignedRecordArchivedByCanon173p4 (c : ElectionRecordCase) (act : ActId) : Prop :=
  ∃ record writtenAt archivedAt deposit event,
    ActualAccurateTranscriptionByCanon173p4 c act record writtenAt ∧
    c.electionPresider c.presider c.tellers.election.event.id ∧
    ActualSignatureByCanon173p4 c record c.secretary writtenAt archivedAt ∧
    ActualSignatureByCanon173p4 c record c.presider writtenAt archivedAt ∧
    (∀ teller, teller ∈ c.tellers.tellers → ActualSignatureByCanon173p4 c record teller writtenAt archivedAt) ∧
    c.archiveOfCollege c.archive c.tellers.election.college ∧
    c.tellers.election.facts.actEvent deposit = some event ∧
    c.tellers.election.facts.facts.eventOccurred event archivedAt ∧
    c.depositInArchive deposit record c.archive ∧ archivedAt.tick ≤ c.assessment.tick ∧
    c.diligentlyPreservedIn record c.archive c.assessment

def ElectionArchiveDutyFulfilledByCanon173p4 (c : ElectionRecordCase) : Prop :=
  ∀ act, ElectionArchiveDutyByCanon173p4 c act → ActualSignedRecordArchivedByCanon173p4 c act

theorem unsigned_teller_record_violates_canon173_archive_duty
    (c : ElectionRecordCase) (act : ActId) (recorded : act ∈ c.electionActs)
    (teller : PhysicalPersonId) (designated : teller ∈ c.tellers.tellers)
    (unsigned : ∀ record writtenAt archivedAt, ActualAccurateTranscriptionByCanon173p4 c act record writtenAt →
      ¬ ActualSignatureByCanon173p4 c record teller writtenAt archivedAt) :
    ¬ ElectionArchiveDutyFulfilledByCanon173p4 c := by
  intro fulfilled
  obtain ⟨record,writtenAt,archivedAt,_,_,written,_,_,_,signed,_,_,_,_,_,_⟩ := fulfilled act recorded
  exact unsigned record writtenAt archivedAt written (signed teller designated)

theorem unarchived_act_violates_canon173_archive_duty
    (c : ElectionRecordCase) (act : ActId) (recorded : act ∈ c.electionActs)
    (missing : ∀ record writtenAt, ActualAccurateTranscriptionByCanon173p4 c act record writtenAt →
      ¬ c.diligentlyPreservedIn record c.archive c.assessment) :
    ¬ ElectionArchiveDutyFulfilledByCanon173p4 c := by
  intro fulfilled
  obtain ⟨record,writtenAt,_,_,_,written,_,_,_,_,_,_,_,_,_,preserved⟩ := fulfilled act recorded
  exact missing record writtenAt written preserved

end CanonLaw.Stage4.ElectionRecord
