import CanonLaw.Stage4.ElectionAcceptance
import CanonLaw.Stage4.ElectionBasics
import CanonLaw.Stage4.ElectionCompromise
import CanonLaw.Stage4.ElectionConfirmation
import CanonLaw.Stage4.ElectionProclamation
import CanonLaw.Stage4.ElectionRecord
import CanonLaw.Stage4.ElectionResponse
import CanonLaw.Stage4.OfficeContinuity
import CanonLaw.Stage4.OfficeLossRoutes
import CanonLaw.Stage4.OfficeNoticeAndEmeritus
import CanonLaw.Stage4.OfficeRemoval
import CanonLaw.Stage4.OfficeResignationProcedure
import CanonLaw.Stage4.OfficeTransfer
import CanonLaw.Stage4.PostulationProcedure
import CanonLaw.Stage4.SimpleOfficeNorms

-- CIC:172:p2@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p2_actual_prior_condition_ignored_not_erased_from_evidence
    (c : VoteCase) (condition : VoteCondition) (attached : condition ∈ c.attachedConditions)
    (before : condition.attachedAt.tick < c.election.event.occurredAt.tick) :
    condition ∈ c.attachedConditions ∧ condition ∉ effectiveConditionsUnder172 c :=
  ⟨attached,preelection_condition_is_ignored c condition before⟩
#print axioms worker1_c172p2_actual_prior_condition_ignored_not_erased_from_evidence

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p2_actual_same_opening_condition_not_ignored
    (c : VoteCase) (condition : VoteCondition) (attached : condition ∈ c.attachedConditions)
    (same : condition.attachedAt = c.election.event.occurredAt) : condition ∈ effectiveConditionsUnder172 c :=
  actual_condition_at_or_after_election_not_ignored_by_canon172p2 c condition attached (by rw [same]; exact Nat.le_refl _)
#print axioms worker1_c172p2_actual_same_opening_condition_not_ignored

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p2_complete_attachment_roster_includes_actual_attachment
    (c : VoteCase) condition event (same : c.attachesConditionTo condition c.ballot)
    (link : c.election.facts.actEvent condition.attachment = some event)
    (actual : c.election.facts.facts.eventOccurred event condition.attachedAt) :
    condition ∈ c.attachedConditions := (c.conditionsExactly condition).mpr ⟨same,event,link,actual⟩
#print axioms worker1_c172p2_complete_attachment_roster_includes_actual_attachment

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c172p2_unrelated_condition_cannot_affect_ballot
    (c : VoteCase) condition (different : ¬ c.attachesConditionTo condition c.ballot) :
    condition ∉ effectiveConditionsUnder172 c := by
  intro included
  exact different ((c.conditionsExactly condition).mp (List.mem_filter.mp included).1).1
#print axioms worker1_c172p2_unrelated_condition_cannot_affect_ballot

-- CIC:173:p1@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p1_two_actual_qualified_tellers_suffice
    (c : TellersCase) (duty : TellerDesignationDutyByCanon173p1 c.plan)
    (exactlyTwo : c.tellers.length = 2) : Canon173TellersReady c :=
  two_designated_member_tellers_meet_canon173 c duty (by rw [exactlyTwo]; exact Nat.le_refl _)
#print axioms worker1_c173p1_two_actual_qualified_tellers_suffice

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p1_duty_without_two_designations_not_ready
    (c : TellersCase) p (planned : c.plan.planned c.plan.college c.plan.election)
    (onlyOne : c.tellers = [p]) : TellerDesignationDutyByCanon173p1 c.plan ∧ ¬ Canon173TellersReady c :=
  ⟨planned,one_teller_does_not_meet_canon173 c p onlyOne⟩
#print axioms worker1_c173p1_duty_without_two_designations_not_ready

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p1_listed_teller_requires_actual_prior_designation
    (c : TellersCase) p (member : p ∈ c.tellers) : ActualTellerDesignationByCanon173p1 c p c.election.event.occurredAt :=
  listed_teller_has_actual_designation_before_election c p member
#print axioms worker1_c173p1_listed_teller_requires_actual_prior_designation

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p1_at_or_after_opening_designation_cannot_count
    (c : TellersCase) p
    (late : ∀ act time, c.designates act p c.election.event.id time → c.election.event.occurredAt.tick ≤ time.tick) :
    p ∉ c.tellers := by
  intro listed
  obtain ⟨act,event,time,_,_,designates,_,_,prior⟩ := (c.tellersExactly p).mp listed
  exact (Nat.not_lt_of_ge (late act time designates)) prior
#print axioms worker1_c173p1_at_or_after_opening_designation_cannot_count

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p1_nonmember_cannot_count_as_designated_teller
    (c : TellersCase) p (outsider : ∀ time, ¬ c.election.memberAt p c.election.college time) : p ∉ c.tellers := by
  intro listed
  obtain ⟨act,event,time,_,_,_,_,member,_⟩ := (c.tellersExactly p).mp listed
  exact outsider time member
#print axioms worker1_c173p1_nonmember_cannot_count_as_designated_teller

-- CIC:173:p2@reconciled
open CanonLaw.Stage4.ElectionRecord CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p2_teller_procedure_duty_does_not_prove_performance
    (c : TallyProcedureCase) (ready : Canon173TellersReady c.tellers)
    (notChecked : ¬ ActualCorrespondenceExaminationByCanon173p2 c) :
    TellerDutyByCanon173p2 c ∧ ¬ TellerDutyFulfilledByCanon173p2 c :=
  ⟨ready,fun fulfilled => notChecked fulfilled.2.2.1⟩
#print axioms worker1_c173p2_teller_procedure_duty_does_not_prove_performance

open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p2_mismatch_against_this_scrutiny_participants
    (c : TallyProcedureCase) (_wholeCollege : c.tally.election.electors = 9)
    (participants : c.tally.participants.length = 5) (papers : c.tally.ballots.length = 6)
    (fulfilled : TellerDutyFulfilledByCanon173p2 c) : c.assessedCorrespondence = false :=
  mismatched_ballot_count_must_be_recorded_as_mismatch c (by simp [participants,papers]) fulfilled
#print axioms worker1_c173p2_mismatch_against_this_scrutiny_participants

open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p2_blank_sheet_counted_as_paper_not_credited_vote
    (c : TallyProcedureCase) sheet (paper : sheet ∈ c.tally.ballots)
    (blank : c.examinedChoice sheet = none) : sheet ∈ c.tally.ballots ∧ sheet ∉ CreditedBallotPapers c := by
  refine ⟨paper,?_⟩
  simp [CreditedBallotPapers, blank]
#print axioms worker1_c173p2_blank_sheet_counted_as_paper_not_credited_vote

open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p2_actual_mismatch_does_not_allow_wrong_announcement
    (c : TallyProcedureCase) p (candidate : p ∈ c.candidates)
    (wrong : c.announcedCount p ≠ ActualVoteCount c p) : ¬ TellerDutyFulfilledByCanon173p2 c :=
  fun fulfilled => wrong (announced_count_must_equal_actual_count c p candidate fulfilled)
#print axioms worker1_c173p2_actual_mismatch_does_not_allow_wrong_announcement

open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p2_received_unexamined_paper_prevents_fulfillment
    (c : TallyProcedureCase) ballot (paper : ballot ∈ c.tally.ballots)
    (notExamined : ¬ ActualPaperScrutinyByCanon173p2 c ballot) : ¬ TellerDutyFulfilledByCanon173p2 c :=
  fun fulfilled => notExamined (fulfilled.2.2.2.1 ballot paper)
#print axioms worker1_c173p2_received_unexamined_paper_prevents_fulfillment

open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p2_exact_received_sheet_cannot_be_omitted
    (c : TallyProcedureCase) ballot (received : c.tally.receivedPaper ballot c.tally.election.event.id c.tally.scrutiny) :
    ballot ∈ c.tally.ballots := (c.tally.ballotsExactly ballot).mpr received
#print axioms worker1_c173p2_exact_received_sheet_cannot_be_omitted

-- CIC:173:p3@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p3_excess_over_actual_voters_despite_smaller_than_whole_college
    (c : ElectionTally) (_college : c.election.electors = 9) (_participants : c.participants.length = 5)
    (voters : c.actualVoters.length = 4) (papers : c.ballots.length = 5) : IneffectiveByCanon173p3 c :=
  excess_votes_make_balloting_ineffective c (by simp [voters,papers])
#print axioms worker1_c173p3_excess_over_actual_voters_despite_smaller_than_whole_college

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p3_equal_actual_paper_and_voter_counts_not_excessive
    (c : ElectionTally) (equal : c.ballots.length = c.actualVoters.length) : ¬ IneffectiveByCanon173p3 c :=
  equal_ballots_and_electors_not_excessive c equal
#print axioms worker1_c173p3_equal_actual_paper_and_voter_counts_not_excessive

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p3_undercount_not_excessive
    (c : ElectionTally) (less : c.ballots.length < c.actualVoters.length) : ¬ IneffectiveByCanon173p3 c := by
  rintro ⟨excess⟩
  exact (Nat.not_lt_of_ge (Nat.le_of_lt less)) excess
#print axioms worker1_c173p3_undercount_not_excessive

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c173p3_actual_attributed_voter_in_exact_scrutiny_roster
    (c : ElectionTally) p ballot (cast : ballot ∈ c.election.ballotActsBy p)
    (same : c.election.ballotScrutiny ballot = c.scrutiny) : p ∈ c.actualVoters :=
  c.includesAttributedVoters p ballot cast same
#print axioms worker1_c173p3_actual_attributed_voter_in_exact_scrutiny_roster

-- CIC:173:p4@reconciled
open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p4_actual_proceeding_duty_without_archive
    (c : ElectionRecordCase) act (actual : act ∈ c.electionActs)
    (missing : ∀ record writtenAt, ActualAccurateTranscriptionByCanon173p4 c act record writtenAt →
      ¬ c.diligentlyPreservedIn record c.archive c.assessment) :
    ElectionArchiveDutyByCanon173p4 c act ∧ ¬ ElectionArchiveDutyFulfilledByCanon173p4 c :=
  ⟨actual,unarchived_act_violates_canon173_archive_duty c act actual missing⟩
#print axioms worker1_c173p4_actual_proceeding_duty_without_archive

open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p4_same_written_record_all_roles_and_actual_archive
    (c : ElectionRecordCase) act record writtenAt archivedAt deposit event
    (written : ActualAccurateTranscriptionByCanon173p4 c act record writtenAt)
    (presider : c.electionPresider c.presider c.tellers.election.event.id)
    (secretarySigned : ActualSignatureByCanon173p4 c record c.secretary writtenAt archivedAt)
    (presiderSigned : ActualSignatureByCanon173p4 c record c.presider writtenAt archivedAt)
    (tellersSigned : ∀ p, p ∈ c.tellers.tellers → ActualSignatureByCanon173p4 c record p writtenAt archivedAt)
    (archive : c.archiveOfCollege c.archive c.tellers.election.college)
    (linked : c.tellers.election.facts.actEvent deposit = some event)
    (actual : c.tellers.election.facts.facts.eventOccurred event archivedAt)
    (deposited : c.depositInArchive deposit record c.archive)
    (before : archivedAt.tick ≤ c.assessment.tick)
    (preserved : c.diligentlyPreservedIn record c.archive c.assessment) :
    ActualSignedRecordArchivedByCanon173p4 c act :=
  ⟨record,writtenAt,archivedAt,deposit,event,written,presider,secretarySigned,presiderSigned,tellersSigned,archive,linked,actual,deposited,before,preserved⟩
#print axioms worker1_c173p4_same_written_record_all_roles_and_actual_archive

open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p4_missing_same_record_teller_signature_not_fulfillment
    (c : ElectionRecordCase) act teller (actual : act ∈ c.electionActs)
    (appointed : teller ∈ c.tellers.tellers)
    (missing : ∀ record writtenAt archivedAt, ActualAccurateTranscriptionByCanon173p4 c act record writtenAt →
      ¬ ActualSignatureByCanon173p4 c record teller writtenAt archivedAt) : ¬ ElectionArchiveDutyFulfilledByCanon173p4 c :=
  unsigned_teller_record_violates_canon173_archive_duty c act actual teller appointed missing
#print axioms worker1_c173p4_missing_same_record_teller_signature_not_fulfillment

open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p4_complete_actual_proceeding_not_omitted
    (c : ElectionRecordCase) act event time
    (proceeding : c.proceedingActOfElection act c.tellers.election.event.id)
    (link : c.tellers.election.facts.actEvent act = some event)
    (occurred : c.tellers.election.facts.facts.eventOccurred event time)
    (before : time.tick ≤ c.assessment.tick) : ElectionArchiveDutyByCanon173p4 c act :=
  (c.electionActsExactly act).mpr ⟨proceeding,event,time,link,occurred,before⟩
#print axioms worker1_c173p4_complete_actual_proceeding_not_omitted

open CanonLaw.Stage4.ElectionRecord in
 theorem worker1_c173p4_signature_after_archive_not_timely
    (c : ElectionRecordCase) record person writtenAt archivedAt
    (late : ∀ signature event time, c.tellers.election.facts.actEvent signature = some event →
      c.tellers.election.facts.facts.eventOccurred event time → c.signsRecord signature person record →
      archivedAt.tick < time.tick) : ¬ ActualSignatureByCanon173p4 c record person writtenAt archivedAt := by
  rintro ⟨signature,event,time,link,actual,_,signs,_,before⟩
  exact (Nat.not_lt_of_ge before) (late signature event time link actual signs)
#print axioms worker1_c173p4_signature_after_archive_not_timely

-- CIC:174:p1@reconciled
open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p1_actual_unanimous_single_outsider_authorization_without_exercise
    (c : CompromiseTransferCase) p (_single : c.commissioners = [p]) (_outsider : ¬ c.memberOfBody p c.college c.transferTime)
    (survey : c.contrarySurveyComplete) (none : ¬ ContraryCompromiseRuleByCanon174p1 c)
    (transfer : WrittenUnanimousTransferByCanon174p1 c)
    (qualified : ∀ person, person ∈ c.commissioners → c.suitable person c.office c.occasion c.transferTime ∧
      c.facultyHeldFromTransferAt c.transferAct person c.college c.office c.occasion c.transferTime) :
    AuthorizedCompromiseByCanon174p1 c := ⟨survey,none,transfer,qualified⟩
#print axioms worker1_c174p1_actual_unanimous_single_outsider_authorization_without_exercise

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p1_one_missing_actual_written_consent_blocks_transfer
    (c : CompromiseTransferCase) voter (elector : voter ∈ c.electors)
    (missing : ¬ ActualWrittenConsentByCanon174p1 c voter) : ¬ AuthorizedCompromiseByCanon174p1 c :=
  missing_one_electors_written_consent_blocks_compromise c voter elector missing
#print axioms worker1_c174p1_one_missing_actual_written_consent_blocks_transfer

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p1_applicable_contrary_statute_blocks_authorization
    (c : CompromiseTransferCase) version
    (contrary : c.applicableLegitimateContraryStatute version c.college c.office c.occasion c.transferTime) :
    ¬ AuthorizedCompromiseByCanon174p1 c := fun authorized => authorized.2.1 ⟨version,Or.inr contrary⟩
#print axioms worker1_c174p1_applicable_contrary_statute_blocks_authorization

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p1_suitable_outsider_exact_faculty_not_membership
    (c : CompromiseTransferCase) p (outside : ¬ c.memberOfBody p c.college c.transferTime)
    (authorized : AuthorizedCompromiseByCanon174p1 c) (commissioned : p ∈ c.commissioners) :
    c.suitable p c.office c.occasion c.transferTime ∧
      c.facultyHeldFromTransferAt c.transferAct p c.college c.office c.occasion c.transferTime :=
  outsider_commissioner_is_not_excluded_merely_as_outsider c p outside authorized commissioned
#print axioms worker1_c174p1_suitable_outsider_exact_faculty_not_membership

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p1_actual_result_requires_exercise_for_same_original_electors
    (c : CompromiseExerciseCase)
    (authorized : AuthorizedCompromiseByCanon174p1 c.transfer)
    (actual : c.transfer.facts.facts.eventOccurred c.actualElection c.electedAt)
    (after : c.transfer.transferTime.tick ≤ c.electedAt.tick)
    (result : c.actualResult c.actualElection c.transfer.office c.candidate c.electedAt)
    (behalf : c.electsOnBehalf c.actualElection c.transfer.transferAct c.transfer.college c.transfer.office c.transfer.occasion c.transfer.electors c.transfer.commissioners)
    (held : ∀ p, p ∈ c.transfer.commissioners → c.transfer.facultyHeldFromTransferAt c.transfer.transferAct p c.transfer.college c.transfer.office c.transfer.occasion c.electedAt) :
    ActualCompromiseElectionByCanon174p1 c := ⟨authorized,actual,after,result,behalf,held⟩
#print axioms worker1_c174p1_actual_result_requires_exercise_for_same_original_electors

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p1_authorized_transfer_without_result_is_not_actual_exercise
    (c : CompromiseExerciseCase) (authorized : AuthorizedCompromiseByCanon174p1 c.transfer)
    (noResult : ¬ c.actualResult c.actualElection c.transfer.office c.candidate c.electedAt) :
    AuthorizedCompromiseByCanon174p1 c.transfer ∧ ¬ ActualCompromiseElectionByCanon174p1 c :=
  ⟨authorized,fun actual => noResult actual.2.2.2.1⟩
#print axioms worker1_c174p1_authorized_transfer_without_result_is_not_actual_exercise

-- CIC:174:p2@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c174p2_all_clerical_body_one_unordained_commissioner_invalid
    (c : ClericalCompromiseCase) p (all : AllClericalBodyByCanon174p2 c)
    (commissioned : p ∈ c.commissioners) (unordained : ¬ c.election.facts.facts.ordainedAt p c.resultAt) :
    CommissionerOrdinationDutyByCanon174p2 c p ∧ InvalidByCanon174p2 c :=
  ⟨⟨all,commissioned⟩,unordained_compromise_elector_invalidates c p all commissioned unordained⟩
#print axioms worker1_c174p2_all_clerical_body_one_unordained_commissioner_invalid

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c174p2_mixed_origination_body_no_this_invalidity
    (c : ClericalCompromiseCase) p (member : c.election.memberAt p c.election.college c.resultAt)
    (notCleric : ¬ c.election.facts.facts.hasStatus p .cleric c.resultAt) : ¬ InvalidByCanon174p2 c :=
  mixed_body_excludes_canon174p2_invalidity c p member notCleric
#print axioms worker1_c174p2_mixed_origination_body_no_this_invalidity

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c174p2_all_commissioners_actually_ordained_no_local_nullity
    (c : ClericalCompromiseCase) (ordained : ∀ p ∈ c.commissioners, c.election.facts.facts.ordainedAt p c.resultAt) :
    ¬ InvalidByCanon174p2 c := all_commissioners_ordained_excludes_canon174p2_invalidity c ordained
#print axioms worker1_c174p2_all_commissioners_actually_ordained_no_local_nullity

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c174p2_actual_commissioner_not_excluded_from_review_roster
    (c : ClericalCompromiseCase) p (commissioned : c.actuallyCommissioned p c.election.event.id) : p ∈ c.commissioners :=
  (c.commissionersExactly p).mpr commissioned
#print axioms worker1_c174p2_actual_commissioner_not_excluded_from_review_roster

-- CIC:174:p3@reconciled
open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p3_contrary_condition_is_not_effective
    (c : CompromiseCase) condition (_attached : condition ∈ c.conditionList)
    (contrary : c.contraryToLaw condition) : ¬ EffectiveConditionsByCanon174p3 c condition :=
  condition_contrary_to_law_is_treated_as_unattached c condition contrary
#print axioms worker1_c174p3_contrary_condition_is_not_effective

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p3_actual_result_unfulfilled_effective_condition_invalidity
    (c : CompromiseCase) condition (result : c.election.facts.facts.eventOccurred c.exerciseEvent c.assessmentAt)
    (effective : EffectiveConditionsByCanon174p3 c condition) (unfulfilled : ¬ c.conditionFulfilled condition) :
    InvalidByCanon174p3 c ∧ ¬ ValidAgainstConditionsByCanon174p3 c :=
  ⟨⟨result,condition,effective,unfulfilled⟩,unfulfilled_lawful_condition_blocks_compromise_validity_route c condition effective unfulfilled⟩
#print axioms worker1_c174p3_actual_result_unfulfilled_effective_condition_invalidity

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p3_uncertain_condition_lawful_classification_blocks_positive_validity
    (c : CompromiseCase) condition (attached : condition ∈ c.conditionList)
    (notContrary : ¬ c.contraryToLaw condition) (notEffective : ¬ EffectiveConditionsByCanon174p3 c condition) :
    ¬ ValidAgainstConditionsByCanon174p3 c := by
  intro valid
  exact (valid.2.1 condition attached).elim notContrary notEffective
#print axioms worker1_c174p3_uncertain_condition_lawful_classification_blocks_positive_validity

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p3_effective_condition_compliance_distinct_from_election_law_observance
    (c : CompromiseCase) p version (survey : c.conditionLawSurveyComplete)
    (classified : ∀ condition ∈ c.conditionList, c.contraryToLaw condition ∨ EffectiveConditionsByCanon174p3 c condition)
    (fulfilled : ∀ condition, EffectiveConditionsByCanon174p3 c condition → c.conditionFulfilled condition)
    (duty : ElectionLawObservanceDutyByCanon174p3 c p version)
    (breach : ¬ c.observedElectionNorm version p c.transfer.occasion c.exerciseEvent c.assessmentAt) :
    ValidAgainstConditionsByCanon174p3 c ∧ ¬ ElectionLawObservedByCanon174p3 c :=
  ⟨⟨survey,classified,fulfilled⟩,fun observed => breach (observed.2 p version duty)⟩
#print axioms worker1_c174p3_effective_condition_compliance_distinct_from_election_law_observance

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c174p3_no_effective_condition_failure_without_actual_attachment
    (c : CompromiseCase) condition (unattached : condition ∉ c.conditionList) :
    ¬ EffectiveConditionsByCanon174p3 c condition := fun h => unattached h.1
#print axioms worker1_c174p3_no_effective_condition_failure_without_actual_attachment

-- CIC:175:main@reconciled
open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175_main_any_established_ground_returns_exact_transferor_right
    (c : CompromiseCase) voter (authorized : AuthorizedCompromiseByCanon174p1 c.transfer)
    (ground : CessationGroundByCanon175 c) (member : voter ∈ c.transfer.electors) :
    CompromiseCeasedByCanon175 c ∧ VoteRightReturnsByCanon175 c voter :=
  ⟨⟨authorized,ground⟩,ceased_compromise_returns_right_to_actual_transferor c voter ⟨authorized,ground⟩ member⟩
#print axioms worker1_c175_main_any_established_ground_returns_exact_transferor_right

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175_main_outsider_not_original_transferor_no_return
    (c : CompromiseCase) p (_ceased : CompromiseCeasedByCanon175 c)
    (outsider : p ∉ c.transfer.electors) : ¬ VoteRightReturnsByCanon175 c p := fun returned => outsider returned.2
#print axioms worker1_c175_main_outsider_not_original_transferor_no_return

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175_main_no_actual_authorized_transfer_no_transfer_cessation
    (c : CompromiseCase) (_ground : CessationGroundByCanon175 c)
    (notAuthorized : ¬ AuthorizedCompromiseByCanon174p1 c.transfer) : ¬ CompromiseCeasedByCanon175 c :=
  fun ceased => notAuthorized ceased.1
#print axioms worker1_c175_main_no_actual_authorized_transfer_no_transfer_cessation

-- CIC:175:maini1@reconciled
open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n1_actual_collective_revocation_while_matter_intact_returns_right
    (c : CompromiseCase) act event time voter
    (linked : c.election.facts.actEvent act = some event)
    (occurred : c.election.facts.facts.eventOccurred event time)
    (revokes : c.revokesCompromise act c.transfer.college c.transfer.transferAct c.transfer.occasion time)
    (competent : c.authorizedCollectiveAct act c.transfer.college time)
    (after : c.transfer.transferTime.tick ≤ time.tick) (before : time.tick ≤ c.assessmentAt.tick)
    (intact : MatterIntactByCanon175n1 c time) (authorized : AuthorizedCompromiseByCanon174p1 c.transfer)
    (transferor : voter ∈ c.transfer.electors) : VoteRightReturnsByCanon175 c voter :=
  prior_group_revocation_returns_electoral_right c ⟨act,event,time,linked,occurred,revokes,competent,after,before,intact⟩ authorized voter transferor
#print axioms worker1_c175n1_actual_collective_revocation_while_matter_intact_returns_right

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n1_prior_actual_exercise_precludes_matter_intact
    (c : CompromiseCase) act p exerciseTime revocationTime
    (actual : ActualCommissionerExercise c act p exerciseTime)
    (before : exerciseTime.tick < revocationTime.tick) : ¬ MatterIntactByCanon175n1 c revocationTime :=
  prior_or_simultaneous_exercise_prevents_matter_intact c act p exerciseTime revocationTime actual (Nat.le_of_lt before)
#print axioms worker1_c175n1_prior_actual_exercise_precludes_matter_intact

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n1_same_instant_exercise_precludes_prior_revocation
    (c : CompromiseCase) act p time (actual : ActualCommissionerExercise c act p time) :
    ¬ MatterIntactByCanon175n1 c time :=
  prior_or_simultaneous_exercise_prevents_matter_intact c act p time time actual (Nat.le_refl _)
#print axioms worker1_c175n1_same_instant_exercise_precludes_prior_revocation

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n1_incomplete_exercise_survey_not_matter_intact
    (c : CompromiseCase) time (incomplete : ¬ c.exerciseSurveyCompleteThrough time) : ¬ MatterIntactByCanon175n1 c time :=
  fun intact => incomplete intact.1
#print axioms worker1_c175n1_incomplete_exercise_survey_not_matter_intact

-- CIC:175:maini2@reconciled
open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n2_due_unfulfilled_effective_condition_restores_right
    (c : CompromiseCase) condition voter (effective : EffectiveConditionsByCanon174p3 c condition)
    (due : c.conditionDueForPerformance condition c.transfer.transferAct c.transfer.occasion c.assessmentAt)
    (review : c.conditionPerformanceReviewComplete condition c.transfer.occasion c.assessmentAt)
    (notFulfilled : ¬ c.conditionFulfilled condition) (authorized : AuthorizedCompromiseByCanon174p1 c.transfer)
    (transferor : voter ∈ c.transfer.electors) : VoteRightReturnsByCanon175 c voter :=
  unmet_lawful_condition_returns_electoral_right c condition ⟨effective,due,review,notFulfilled⟩ authorized voter transferor
#print axioms worker1_c175n2_due_unfulfilled_effective_condition_restores_right

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n2_future_condition_not_yet_due_no_this_ground
    (c : CompromiseCase) condition (_notFulfilled : ¬ c.conditionFulfilled condition)
    (notDue : ¬ c.conditionDueForPerformance condition c.transfer.transferAct c.transfer.occasion c.assessmentAt) :
    ¬ UnfulfilledConditionByCanon175n2 c condition := fun failure => notDue failure.2.1
#print axioms worker1_c175n2_future_condition_not_yet_due_no_this_ground

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n2_contrary_condition_not_a_cessation_ground
    (c : CompromiseCase) condition (contrary : c.contraryToLaw condition) :
    ¬ UnfulfilledConditionByCanon175n2 c condition := unlawful_condition_cannot_trigger_canon175_unmet_condition_route c condition contrary
#print axioms worker1_c175n2_contrary_condition_not_a_cessation_ground

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n2_incomplete_review_not_actual_due_failure
    (c : CompromiseCase) condition
    (incomplete : ¬ c.conditionPerformanceReviewComplete condition c.transfer.occasion c.assessmentAt) :
    ¬ UnfulfilledConditionByCanon175n2 c condition := fun failure => incomplete failure.2.2.1
#print axioms worker1_c175n2_incomplete_review_not_actual_due_failure

-- CIC:175:maini3@reconciled
open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n3_actual_same_compromise_completed_null_returns_right
    (c : CompromiseCase) time voter (actual : c.election.facts.facts.eventOccurred c.exerciseEvent time)
    (completed : c.completionOfCompromiseElection c.exerciseEvent c.transfer.transferAct c.transfer.occasion time)
    (after : c.transfer.transferTime.tick ≤ time.tick) (before : time.tick ≤ c.assessmentAt.tick)
    (null : c.nullityOfCompromiseElection c.exerciseEvent c.transfer.transferAct c.transfer.occasion c.assessmentAt)
    (authorized : AuthorizedCompromiseByCanon174p1 c.transfer) (transferor : voter ∈ c.transfer.electors) :
    VoteRightReturnsByCanon175 c voter := completed_null_election_returns_electoral_right c ⟨time,actual,completed,after,before,null⟩ authorized voter transferor
#print axioms worker1_c175n3_actual_same_compromise_completed_null_returns_right

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n3_uncompleted_attempt_no_this_ground
    (c : CompromiseCase) (uncompleted : ∀ time, ¬ c.completionOfCompromiseElection c.exerciseEvent c.transfer.transferAct c.transfer.occasion time) :
    ¬ NullCompletedCompromiseElectionByCanon175n3 c := by
  rintro ⟨time,_,completed,_,_,_⟩
  exact uncompleted time completed
#print axioms worker1_c175n3_uncompleted_attempt_no_this_ground

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n3_not_null_same_election_no_completed_null_ground
    (c : CompromiseCase) (notNull : ¬ c.nullityOfCompromiseElection c.exerciseEvent c.transfer.transferAct c.transfer.occasion c.assessmentAt) :
    ¬ NullCompletedCompromiseElectionByCanon175n3 c := fun ⟨_,_,_,_,_,null⟩ => notNull null
#print axioms worker1_c175n3_not_null_same_election_no_completed_null_ground

open CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c175n3_later_actual_completion_not_cessation_yet
    (c : CompromiseCase)
    (later : ∀ time, c.completionOfCompromiseElection c.exerciseEvent c.transfer.transferAct c.transfer.occasion time → c.assessmentAt.tick < time.tick) :
    ¬ NullCompletedCompromiseElectionByCanon175n3 c := by
  rintro ⟨time,_,completed,_,before,_⟩
  exact (Nat.not_lt_of_ge before) (later time completed)
#print axioms worker1_c175n3_later_actual_completion_not_cessation_yet

-- CIC:176:main@reconciled
open CanonLaw.Stage4.ElectionProclamation CanonLaw.Stage4.CollegialVoting in
 theorem worker1_c176_actual_elected_result_without_proclamation_has_duty
    (c : ProclamationCase) winner presider (default : DefaultProclamationRuleByCanon176 c)
    (winnerResult : ElectedByCanon119n1 c.election winner)
    (role : c.presidesOver presider c.election.meeting.college c.resultAt)
    (noAnnouncement : ¬ ActualProclamationByCanon176 c winner) :
    ElectedByCanon176 c winner ∧ ProclamationDutyByCanon176 c winner presider ∧ ¬ ProclamationDutySatisfiedByCanon176 c winner :=
  ⟨⟨default,winnerResult⟩,⟨⟨default,winnerResult⟩,role⟩,announcement_of_other_candidate_does_not_satisfy_winner_duty c winner noAnnouncement⟩
#print axioms worker1_c176_actual_elected_result_without_proclamation_has_duty

open CanonLaw.Stage4.ElectionProclamation in
 theorem worker1_c176_actual_competent_presider_same_result_announcement_fulfills
    (c : ProclamationCase) winner (elected : ElectedByCanon176 c winner) act event time presider
    (linked : c.facts.actEvent act = some event) (occurred : c.facts.facts.eventOccurred event time)
    (actor : c.facts.facts.participant act (.physical presider) .actor)
    (role : c.presidesOver presider c.election.meeting.college time)
    (announces : c.announces act c.election.eventId winner c.election.meeting.college)
    (after : c.resultAt.tick ≤ time.tick) : ProclamationDutySatisfiedByCanon176 c winner :=
  ⟨elected,act,event,time,presider,linked,occurred,actor,role,announces,after⟩
#print axioms worker1_c176_actual_competent_presider_same_result_announcement_fulfills

open CanonLaw.Stage4.ElectionProclamation in
 theorem worker1_c176_applicable_contrary_rule_blocks_default_status
    (c : ProclamationCase) winner rule (other : c.applicableContraryLawOrStatute rule c.election.meeting.college c.election.eventId c.resultAt) :
    ¬ ElectedByCanon176 c winner := fun elected => elected.1.2 ⟨rule,other⟩
#print axioms worker1_c176_applicable_contrary_rule_blocks_default_status

open CanonLaw.Stage4.ElectionProclamation in
 theorem worker1_c176_actual_announcement_wrong_election_or_candidate_not_fulfilled
    (c : ProclamationCase) winner
    (wrong : ∀ act, ¬ c.announces act c.election.eventId winner c.election.meeting.college) :
    ¬ ActualProclamationByCanon176 c winner := by
  rintro ⟨act,event,time,presider,_,_,_,_,announces,_⟩
  exact wrong act announces
#print axioms worker1_c176_actual_announcement_wrong_election_or_candidate_not_fulfilled

open CanonLaw.Stage4.ElectionProclamation CanonLaw.Stage4.CollegialVoting in
 theorem worker1_c176_no_quorum_blocks_default_even_with_proclamation
    (c : ProclamationCase) winner (_proclamation : ActualProclamationByCanon176 c winner)
    (noQuorum : ¬ QuorumByCanon119 c.election.meeting) : ¬ ElectedByCanon176 c winner :=
  no_quorum_blocks_canon176_default_result c winner noQuorum
#print axioms worker1_c176_no_quorum_blocks_default_even_with_proclamation

-- CIC:177:p1@reconciled
open CanonLaw.Stage4.ElectionResponse CanonLaw.Ontology in
 theorem worker1_c177p1_actual_result_without_notice_still_has_notification_duty
    (c : ElectionResponseCase) (none : ¬ ResponseDutyByCanon177p1 c) :
    NotificationDutyByCanon177p1 c ∧ ¬ ElectionWithoutEffectByCanon177p1 c := by
  refine ⟨c.actualElection,?_⟩
  intro noEffect
  obtain ⟨notice,time,first,_,_⟩ := noEffect.1
  exact none ⟨notice,time,first⟩
#print axioms worker1_c177p1_actual_result_without_notice_still_has_notification_duty

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p1_prompt_received_notice_fulfills_notification
    (c : ElectionResponseCase) notice
    (first : FirstReceivedNoticeByCanon177p1 c notice c.earliestFeasibleNotice) :
    ImmediateNotificationByCanon177p1 c ∧ ResponseDutyByCanon177p1 c :=
  ⟨⟨c.actualElection,notice,c.earliestFeasibleNotice,first,rfl⟩,notice,c.earliestFeasibleNotice,first⟩
#print axioms worker1_c177p1_prompt_received_notice_fulfills_notification

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p1_timely_refusal_is_response_not_silence
    (c : ElectionResponseCase) act time
    (refused : TimelyResponseActByCanon177p1 c act .rejects time) :
    TimelyResponseByCanon177p1 c ∧ ¬ ElectionWithoutEffectByCanon177p1 c :=
  ⟨⟨act,.rejects,time,refused⟩,fun noEffect => noEffect.2.2 ⟨act,.rejects,time,refused⟩⟩
#print axioms worker1_c177p1_timely_refusal_is_response_not_silence

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p1_period_still_open_blocks_no_effect
    (c : ElectionResponseCase)
    (within : c.responseClock.withinDays c.assessmentAt 8) :
    ¬ ElectionWithoutEffectByCanon177p1 c := by
  rintro ⟨⟨notice,time,first,start,elapsed⟩,_,_⟩
  exact (Nat.not_lt_of_ge elapsed.2.2.2) within.2.2.2
#print axioms worker1_c177p1_period_still_open_blocks_no_effect

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p1_elapsed_complete_silence_ends_effect
    (c : ElectionResponseCase) notice time (first : FirstReceivedNoticeByCanon177p1 c notice time)
    (start : c.responseClock.start = time)
    (elapsed : c.responseClock.elapsedDays c.assessmentAt 8)
    (complete : c.responseSurveyComplete) (silent : ¬ TimelyResponseByCanon177p1 c) :
    ElectionWithoutEffectByCanon177p1 c :=
  silence_through_eight_useful_days_leaves_election_without_effect c ⟨notice,time,first,start,elapsed⟩ complete silent
#print axioms worker1_c177p1_elapsed_complete_silence_ends_effect

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p1_second_notice_cannot_reset_first_received_date
    (c : ElectionResponseCase) earlier later firstTime laterTime
    (occurred : c.election.facts.facts.eventOccurred earlier firstTime)
    (received : c.noticeReceivedFor earlier c.elected c.resultEvent c.office)
    (laterDate : firstTime.tick < laterTime.tick) :
    ¬ FirstReceivedNoticeByCanon177p1 c later laterTime := by
  intro first
  exact (Nat.not_le_of_gt laterDate) (first.2.2.2.2.2 earlier firstTime occurred received)
#print axioms worker1_c177p1_second_notice_cannot_reset_first_received_date

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p1_wrong_presider_cannot_establish_actual_response
    (c : ElectionResponseCase) act kind time
    (wrong : ∀ presider, c.communicatesResponse act c.elected presider c.resultEvent c.office kind →
      ¬ c.presiderAt presider c.responseBody time) :
    ¬ ActualResponseByCanon177p1 c act kind time := by
  rintro ⟨event,presider,_,_,_,role,communicated,_,_⟩
  exact wrong presider communicated role
#print axioms worker1_c177p1_wrong_presider_cannot_establish_actual_response

-- CIC:177:p2@reconciled
open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p2_no_notice_and_no_rejection_prevents_loss
    (c : ElectionResponseCase) (noNotice : ¬ ResponseDutyByCanon177p1 c)
    (noRejection : ¬ RejectedByCanon177p2 c) :
    ¬ NotAcceptedByCanon177p2 c := by
  rintro ⟨when,loss⟩
  cases loss with
  | inl rejection => exact noRejection ⟨when,rejection⟩
  | inr expiry =>
    obtain ⟨notice,time,first,_,_⟩ := expiry.2.1
    exact noNotice ⟨notice,time,first⟩
#print axioms worker1_c177p2_no_notice_and_no_rejection_prevents_loss

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p2_actual_rejection_bars_every_identified_right_even_later_acceptance
    (c : ElectionResponseCase) atTime
    (rejection : RejectedAtByCanon177p2 c atTime)
    (later : ∃ act time, ActualResponseByCanon177p1 c act .accepts time ∧ atTime.tick < time.tick) :
    ∀ right, ¬ RightFromElectionByCanon177p2 c right :=
  later_acceptance_cannot_reverse_rejection_of_same_election c atTime rejection later
#print axioms worker1_c177p2_actual_rejection_bars_every_identified_right_even_later_acceptance

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p2_prior_timely_acceptance_blocks_refusal_loss
    (c : ElectionResponseCase) refusalTime act time
    (accepted : TimelyResponseActByCanon177p1 c act .accepts time) (prior : time.tick ≤ refusalTime.tick) :
    ¬ RejectedAtByCanon177p2 c refusalTime :=
  fun refusal => refusal.2.2 ⟨act,time,accepted,prior⟩
#print axioms worker1_c177p2_prior_timely_acceptance_blocks_refusal_loss

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p2_expired_unaccepted_old_election_does_not_bar_reelection
    (c : ElectionResponseCase) when
    (expired : ExpiredUnacceptedAtByCanon177p2 c when)
    (eligible : c.otherwiseEligibleForReelection c.elected c.office) :
    (∀ right, ¬ RightFromElectionByCanon177p2 c right) ∧ MayBeReelectedByCanon177p2 c :=
  ⟨nonacceptance_excludes_right_from_that_election c ⟨when,Or.inr expired⟩,⟨⟨when,Or.inr expired⟩,eligible⟩⟩
#print axioms worker1_c177p2_expired_unaccepted_old_election_does_not_bar_reelection

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p2_first_knowledge_duty_without_actual_new_election
    (c : ElectionResponseCase) notice knownAt
    (knowledge : FirstKnowledgeOfNonacceptanceByCanon177p2 c notice knownAt)
    (none : ∀ event time, ¬ ActualTimelyNewElectionByCanon177p2 c knownAt event time) :
    NewElectionDutyByCanon177p2 c ∧ ¬ MeetsNewElectionDutyByCanon177p2 c := by
  refine ⟨⟨notice,knownAt,knowledge⟩,?_⟩
  intro met
  obtain ⟨event,time,actual⟩ := met notice knownAt knowledge
  exact none event time actual
#print axioms worker1_c177p2_first_knowledge_duty_without_actual_new_election

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p2_actual_election_on_final_calendar_day_qualifies
    (c : ElectionResponseCase) knownAt event time
    (occurred : c.election.facts.facts.eventOccurred event time)
    (distinct : event ≠ c.resultEvent)
    (newElection : c.newElectionOfCollege event c.responseBody c.office c.resultEvent)
    (after : knownAt.tick ≤ time.tick) (byAssessment : time.tick ≤ c.assessmentAt.tick)
    (verified : c.calendarVerified) (lastDay : c.dateAt time = NewElectionDeadlineByCanon177p2 c knownAt) :
    ActualTimelyNewElectionByCanon177p2 c knownAt event time :=
  ⟨occurred,distinct,newElection,after,byAssessment,verified,by rw [lastDay]; exact Nat.le_refl _⟩
#print axioms worker1_c177p2_actual_election_on_final_calendar_day_qualifies

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p2_after_last_calendar_day_is_late
    (c : ElectionResponseCase) knownAt event time
    (late : c.calendar.ordinalDay (NewElectionDeadlineByCanon177p2 c knownAt) <
      c.calendar.ordinalDay (c.dateAt time)) :
    ¬ ActualTimelyNewElectionByCanon177p2 c knownAt event time :=
  fun actual => (Nat.not_lt_of_ge actual.2.2.2.2.2.2) late
#print axioms worker1_c177p2_after_last_calendar_day_is_late

open CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c177p2_knowledge_wrong_body_or_result_no_duty
    (c : ElectionResponseCase)
    (wrong : ∀ event time, ¬ c.nonacceptanceKnownAt event c.responseBody c.resultEvent c.office time) :
    ¬ NewElectionDutyByCanon177p2 c := by
  rintro ⟨event,time,knowledge⟩
  exact wrong event time knowledge.2.1
#print axioms worker1_c177p2_knowledge_wrong_body_or_result_no_duty

-- CIC:178:main@reconciled
open CanonLaw.Stage4.ElectionAcceptance in
 theorem worker1_c178_actual_title_without_confirmation_gives_full_right_at_acceptance
    (c : AcceptedElectionCase) (title : AcceptedElectionTitleByCanon178 c)
    (complete : c.confirmationSurveyComplete) (notRequired : ¬ c.confirmationRequired) :
    ObtainsOfficeInFullRightByCanon178 c c.acceptanceEvent.occurredAt :=
  accepted_election_without_confirmation_gives_office_immediately c title complete notRequired
#print axioms worker1_c178_actual_title_without_confirmation_gives_full_right_at_acceptance

open CanonLaw.Stage4.ElectionAcceptance in
 theorem worker1_c178_positive_confirmation_rule_only_right
    (c : AcceptedElectionCase) (title : AcceptedElectionTitleByCanon178 c) source
    (required : c.applicableConfirmationRequirement source c.resultEvent c.office c.acceptanceEvent.occurredAt) :
    ObtainsOnlyRightToOfficeByCanon178 c c.acceptanceEvent.occurredAt ∧
    ¬ ObtainsOfficeInFullRightByCanon178 c c.acceptanceEvent.occurredAt := by
  have right := accepted_election_needing_confirmation_gives_only_right c title ⟨source,required⟩
  exact ⟨right,fun full => full_office_and_right_only_routes_are_disjoint c _ ⟨full,right⟩⟩
#print axioms worker1_c178_positive_confirmation_rule_only_right

open CanonLaw.Stage4.ElectionAcceptance in
 theorem worker1_c178_designation_without_canonical_office_election_has_no_effect
    (c : AcceptedElectionCase) (noTitle : ¬ c.canonicalOfficeElection c.resultEvent c.office c.person)
    (time : CanonLaw.Ontology.Instant) : ¬ ∃ outcome, Canon178Effect c time outcome := by
  rintro ⟨outcome,effect⟩
  cases effect with
  | officeInFullRight title _ _ _ => exact noTitle title.1
  | rightToOfficeOnly title _ _ => exact noTitle title.1
#print axioms worker1_c178_designation_without_canonical_office_election_has_no_effect

open CanonLaw.Stage4.ElectionAcceptance in
 theorem worker1_c178_incomplete_confirmation_survey_cannot_grant_full_office
    (c : AcceptedElectionCase) (incomplete : ¬ c.confirmationSurveyComplete)
    (time : CanonLaw.Ontology.Instant) : ¬ ObtainsOfficeInFullRightByCanon178 c time := by
  intro full
  cases full with
  | officeInFullRight _ review _ _ => exact incomplete review
#print axioms worker1_c178_incomplete_confirmation_survey_cannot_grant_full_office

open CanonLaw.Stage4.ElectionAcceptance CanonLaw.Stage4.ElectionResponse in
 theorem worker1_c178_earlier_nonacceptance_blocks_revival
    (c : AcceptedElectionCase) lossTime
    (loss : NonacceptanceAtByCanon177p2 c.response lossTime)
    (earlier : lossTime.tick ≤ c.acceptanceEvent.occurredAt.tick) :
    ¬ AcceptedElectionTitleByCanon178 c :=
  fun title => title.2.2 ⟨lossTime,loss,earlier⟩
#print axioms worker1_c178_earlier_nonacceptance_blocks_revival

open CanonLaw.Stage4.ElectionAcceptance in
 theorem worker1_c178_no_effect_before_actual_acceptance
    (c : AcceptedElectionCase) time (earlier : time.tick < c.acceptanceEvent.occurredAt.tick) :
    ¬ ∃ outcome, Canon178Effect c time outcome :=
  no_canon178_effect_precedes_acceptance c time earlier
#print axioms worker1_c178_no_effect_before_actual_acceptance

-- CIC:179:p1@reconciled
open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p1_duty_before_deadline_without_request_no_deprivation
    (c : ConfirmationCase) (duty : ConfirmationRequestDutyByCanon179p1 c)
    (openPeriod : c.requestClock.withinDays c.assessmentAt 8) :
    ConfirmationRequestDutyByCanon179p1 c ∧ ¬ DeprivedOfElectionRightsByCanon179p1 c :=
  ⟨duty,fun loss => (Nat.not_lt_of_ge loss.2.1.2.2.2) openPeriod.2.2.2⟩
#print axioms worker1_c179p1_duty_before_deadline_without_request_no_deprivation

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p1_actual_authorized_agent_same_election_request_in_time
    (c : ConfirmationCase) act event actor time
    (linked : c.accepted.election.facts.actEvent act = some event)
    (occurred : c.accepted.election.facts.facts.eventOccurred event time)
    (actualActor : c.accepted.election.facts.facts.participant act actor .actor)
    (agent : c.authorizedAgentAt actor c.accepted.person c.accepted.resultEvent time)
    (seeks : c.seeksConfirmation act c.accepted.resultEvent c.accepted.office c.competentAuthority)
    (competent : c.competentForResultAt c.competentAuthority c.accepted.resultEvent c.accepted.office time)
    (after : c.accepted.acceptanceEvent.occurredAt.tick ≤ time.tick) (byAssessment : time.tick ≤ c.assessmentAt.tick)
    (within : c.requestClock.withinDays time 8) :
    TimelyConfirmationRequestByCanon179p1 c :=
  ⟨act,time,⟨actor,event,linked,occurred,actualActor,Or.inr agent,seeks,competent,after,byAssessment⟩,within⟩
#print axioms worker1_c179p1_actual_authorized_agent_same_election_request_in_time

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p1_wrong_competence_blocks_request
    (c : ConfirmationCase)
    (incompetent : ∀ time, ¬ c.competentForResultAt c.competentAuthority c.accepted.resultEvent c.accepted.office time) :
    ¬ TimelyConfirmationRequestByCanon179p1 c := by
  rintro ⟨act,time,actual,within⟩
  obtain ⟨actor,event,_,_,_,_,_,competent,_,_⟩ := actual
  exact incompetent time competent
#print axioms worker1_c179p1_wrong_competence_blocks_request

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p1_elapsed_complete_reviews_no_request_or_proof_deprives
    (c : ConfirmationCase) (duty : ConfirmationRequestDutyByCanon179p1 c)
    (elapsed : c.requestClock.elapsedDays c.assessmentAt 8)
    (completeReq : c.requestSurveyComplete) (none : ¬ TimelyConfirmationRequestByCanon179p1 c)
    (completeImp : c.impedimentSurveyComplete) (noProof : ¬ JustImpedimentProvedByCanon179p1 c) :
    DeprivedOfElectionRightsByCanon179p1 c :=
  no_request_without_proved_impediment_forfeits_rights c duty elapsed completeReq none completeImp noProof
#print axioms worker1_c179p1_elapsed_complete_reviews_no_request_or_proof_deprives

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p1_proved_prevention_of_timely_request_excludes_deprivation
    (c : ConfirmationCase) evidence provedAt started ended
    (occurred : c.accepted.election.facts.facts.eventOccurred evidence provedAt)
    (byAssessment : provedAt.tick ≤ c.assessmentAt.tick)
    (afterAcceptance : c.accepted.acceptanceEvent.occurredAt.tick ≤ started.tick)
    (during : started.tick ≤ ended.tick) (priorProof : ended.tick ≤ provedAt.tick)
    (within : c.requestClock.withinDays started 8)
    (proved : c.provedPreventedTimelyRequestByJustImpediment evidence c.accepted.person c.accepted.resultEvent c.accepted.office started ended) :
    ¬ DeprivedOfElectionRightsByCanon179p1 c :=
  just_impediment_blocks_canon179_deprivation c ⟨evidence,provedAt,started,ended,occurred,byAssessment,afterAcceptance,during,priorProof,within,proved⟩
#print axioms worker1_c179p1_proved_prevention_of_timely_request_excludes_deprivation

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p1_incomplete_just_impediment_survey_prevents_loss_finding
    (c : ConfirmationCase) (incomplete : ¬ c.impedimentSurveyComplete) :
    ¬ DeprivedOfElectionRightsByCanon179p1 c := fun loss => incomplete loss.2.2.2.2.1
#print axioms worker1_c179p1_incomplete_just_impediment_survey_prevents_loss_finding

-- CIC:179:p2@reconciled
open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p2_eligible_found_suitable_actual_lawful_election_prohibits_denial
    (c : ConfirmationCase) act time
    (finding : ActualSuitabilityFindingByCanon179p2 c act time) (before : time.tick ≤ c.assessmentAt.tick)
    (competent : c.competentForResultAt c.competentAuthority c.accepted.resultEvent c.accepted.office c.assessmentAt)
    (lawful : c.electionAccordingToLaw c.accepted.resultEvent c.accepted.person c.accepted.office)
    (noDenial : ∀ denial when, ¬ ActualDenialByCanon179p2 c denial when) :
    MustNotDenyByCanon179p2 c ∧ ¬ DenialViolatesCanon179p2 c := by
  refine ⟨suitability_and_lawful_election_bar_denial c act time finding before competent lawful,?_⟩
  rintro ⟨denial,when,_,actual⟩
  exact noDenial denial when actual
#print axioms worker1_c179p2_eligible_found_suitable_actual_lawful_election_prohibits_denial

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p2_actual_same_candidate_denial_while_prohibited_violates
    (c : ConfirmationCase) act event time
    (prohibited : MustNotDenyAtByCanon179p2 c time)
    (linked : c.accepted.election.facts.actEvent act = some event)
    (occurred : c.accepted.election.facts.facts.eventOccurred event time)
    (actor : c.accepted.election.facts.facts.participant act c.competentAuthority .actor)
    (denied : c.deniesConfirmationFor act c.accepted.resultEvent c.accepted.office c.accepted.person)
    (afterAcceptance : c.accepted.acceptanceEvent.occurredAt.tick ≤ time.tick) :
    DenialViolatesCanon179p2 c :=
  denying_suitable_lawful_election_violates_canon179 c act time prohibited
    ⟨⟨event,linked,occurred⟩,actor,prohibited.2.1,denied,afterAcceptance,prohibited.2.2.2.2⟩
#print axioms worker1_c179p2_actual_same_candidate_denial_while_prohibited_violates

open CanonLaw.Stage4.ElectionConfirmation CanonLaw.Stage4.OfficeSuitability in
 theorem worker1_c179p2_abstract_suitability_without_actual_finding_insufficient
    (c : ConfirmationCase) (_suitable : PromotableByCanon149p1 c.suitability)
    (none : ∀ act time, ¬ ActualSuitabilityFindingByCanon179p2 c act time) :
    ¬ MustNotDenyByCanon179p2 c := by
  intro prohibited
  obtain ⟨act,time,finding,_⟩ := prohibited.2.2.1
  exact none act time finding
#print axioms worker1_c179p2_abstract_suitability_without_actual_finding_insufficient

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p2_later_finding_cannot_make_prior_denial_violate
    (c : ConfirmationCase) when
    (later : ∀ act time, ActualSuitabilityFindingByCanon179p2 c act time → when.tick < time.tick) :
    ¬ MustNotDenyAtByCanon179p2 c when := by
  intro prohibited
  obtain ⟨act,time,finding,before⟩ := prohibited.2.2.1
  exact (Nat.not_le_of_gt (later act time finding)) before
#print axioms worker1_c179p2_later_finding_cannot_make_prior_denial_violate

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p2_other_result_or_office_denial_not_same_case
    (c : ConfirmationCase)
    (wrong : ∀ act, ¬ c.deniesConfirmationFor act c.accepted.resultEvent c.accepted.office c.accepted.person) :
    ¬ DenialViolatesCanon179p2 c := by
  rintro ⟨act,time,_,actual⟩
  exact wrong act actual.2.2.2.1
#print axioms worker1_c179p2_other_result_or_office_denial_not_same_case

-- CIC:179:p3@reconciled
open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p3_actual_oral_confirmation_has_unfulfilled_writing_duty
    (c : ConfirmationCase) act time (actual : ActualConfirmationByCanon179p3 c act time)
    (oral : ¬ WrittenFormOfConfirmationByCanon179p3 c act time) :
    DutyToGiveConfirmationInWritingByCanon179p3 c act time ∧ ¬ ConfirmationWritingDutyByCanon179p3 c :=
  ⟨actual,oral_confirmation_does_not_meet_writing_duty c act time actual oral⟩
#print axioms worker1_c179p3_actual_oral_confirmation_has_unfulfilled_writing_duty

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p3_same_actual_issued_instrument_fulfills
    (c : ConfirmationCase) act time instrument event
    (actual : ActualConfirmationByCanon179p3 c act time)
    (linked : c.accepted.election.facts.actEvent instrument = some event)
    (occurred : c.accepted.election.facts.facts.eventOccurred event time)
    (writtenForm : c.givenInWriting instrument act c.accepted.resultEvent c.accepted.office c.accepted.person) :
    WrittenConfirmationByCanon179p3 c :=
  ⟨act,time,actual,⟨instrument,event,linked,occurred,writtenForm⟩⟩
#print axioms worker1_c179p3_same_actual_issued_instrument_fulfills

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p3_writing_wrong_result_or_person_not_sufficient
    (c : ConfirmationCase) act time
    (wrong : ∀ instrument, ¬ c.givenInWriting instrument act c.accepted.resultEvent c.accepted.office c.accepted.person) :
    ¬ WrittenFormOfConfirmationByCanon179p3 c act time := by
  rintro ⟨instrument,event,_,_,given⟩
  exact wrong instrument given
#print axioms worker1_c179p3_writing_wrong_result_or_person_not_sufficient

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p3_no_actual_confirmation_does_not_establish_written_confirmation
    (c : ConfirmationCase) (none : ∀ act time, ¬ ActualConfirmationByCanon179p3 c act time) :
    ¬ WrittenConfirmationByCanon179p3 c := by
  rintro ⟨act,time,actual,_⟩
  exact none act time actual
#print axioms worker1_c179p3_no_actual_confirmation_does_not_establish_written_confirmation

-- CIC:179:p4@reconciled
open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p4_actual_spiritual_or_temporal_administration_before_notice_null
    (c : ConfirmationCase) act time
    (actual : ActualAdministrationByCanon179p4 c act time)
    (forbidden : AdministrationForbiddenByCanon179p4 c time) :
    NullAdministrationByCanon179p4 c act time :=
  administration_before_confirmation_notice_is_null c act time actual forbidden
#print axioms worker1_c179p4_actual_spiritual_or_temporal_administration_before_notice_null

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p4_forbidden_without_actual_act_has_no_null_act
    (c : ConfirmationCase) act time
    (forbidden : AdministrationForbiddenByCanon179p4 c time)
    (noAct : ¬ ActualAdministrationByCanon179p4 c act time) :
    AdministrationForbiddenByCanon179p4 c time ∧ ¬ NullAdministrationByCanon179p4 c act time := by
  refine ⟨forbidden,?_⟩
  intro nullAct
  cases nullAct with
  | beforeNotice actual _ => exact noAct actual
#print axioms worker1_c179p4_forbidden_without_actual_act_has_no_null_act

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p4_actual_notice_at_same_instant_blocks_prior_notice_prohibition
    (c : ConfirmationCase) time
    (title : c.accepted.canonicalOfficeElection c.accepted.resultEvent c.accepted.office c.accepted.person)
    (notice : NotifiedConfirmationByCanon179 c time) :
    MayAdministerByCanon179p4 c time ∧ ¬ AdministrationForbiddenByCanon179p4 c time :=
  ⟨⟨title,time,notice,Nat.le_refl _⟩,fun forbidden => forbidden.2.2.2.2 ⟨time,notice,Nat.le_refl _⟩⟩
#print axioms worker1_c179p4_actual_notice_at_same_instant_blocks_prior_notice_prohibition

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p4_no_proof_of_writing_does_not_defeat_actual_legally_recognized_notice
    (c : ConfirmationCase) act decisionTime event noticeTime
    (title : c.accepted.canonicalOfficeElection c.accepted.resultEvent c.accepted.office c.accepted.person)
    (notice : ActualNotificationByCanon179 c act decisionTime event noticeTime)
    (_noWrittenProof : ¬ WrittenFormOfConfirmationByCanon179p3 c act decisionTime) :
    MayAdministerByCanon179p4 c noticeTime :=
  ⟨title,noticeTime,⟨act,decisionTime,event,notice⟩,Nat.le_refl _⟩
#print axioms worker1_c179p4_no_proof_of_writing_does_not_defeat_actual_legally_recognized_notice

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p4_incomplete_review_blocks_nullity
    (c : ConfirmationCase) act time (incomplete : ¬ c.confirmationNoticeReviewComplete time) :
    ¬ NullAdministrationByCanon179p4 c act time := by
  intro nullAct
  cases nullAct with
  | beforeNotice _ forbidden => exact incomplete forbidden.2.2.2.1
#print axioms worker1_c179p4_incomplete_review_blocks_nullity

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p4_wrong_candidate_or_office_notice_has_no_effect_here
    (c : ConfirmationCase) time
    (wrong : ∀ event act, ¬ c.noticeOfConfirmationFor event c.accepted.person act c.accepted.resultEvent c.accepted.office) :
    ¬ NotifiedConfirmationByCanon179 c time := by
  rintro ⟨act,decisionTime,event,notice⟩
  exact wrong event act notice.2.2.1
#print axioms worker1_c179p4_wrong_candidate_or_office_notice_has_no_effect_here

-- CIC:179:p5@reconciled
open CanonLaw.Stage4.ElectionConfirmation CanonLaw.Stage4.ElectionAcceptance in
 theorem worker1_c179p5_first_actual_notice_subsisting_title_default_gives_full_office
    (c : ConfirmationCase) time
    (first : FirstConfirmationNoticeByCanon179p5 c time)
    (title : AcceptedElectionTitleByCanon178 c.accepted)
    (right : c.rightToOfficeSubsistsAt c.accepted.resultEvent c.accepted.office c.accepted.person time)
    (review : c.contraryLawSurveyComplete time)
    (none : ¬ ∃ source, c.contraryOfficeAcquisitionLaw source c.accepted.resultEvent c.accepted.office c.accepted.person time) :
    FullOfficeByCanon179p5 c time :=
  notified_confirmation_confers_full_office_by_default c time first title right ⟨review,none⟩
#print axioms worker1_c179p5_first_actual_notice_subsisting_title_default_gives_full_office

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p5_applicable_contrary_rule_blocks_default_office_effect
    (c : ConfirmationCase) time source
    (rule : c.contraryOfficeAcquisitionLaw source c.accepted.resultEvent c.accepted.office c.accepted.person time) :
    ¬ FullOfficeByCanon179p5 c time := by
  intro acquired
  cases acquired with
  | afterNotice _ _ _ default => exact default.2 ⟨source,rule⟩
#print axioms worker1_c179p5_applicable_contrary_rule_blocks_default_office_effect

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p5_second_actual_notice_does_not_newly_confer
    (c : ConfirmationCase) earlier later (first : NotifiedConfirmationByCanon179 c earlier)
    (before : earlier.tick < later.tick) : ¬ FullOfficeByCanon179p5 c later := by
  intro acquired
  cases acquired with
  | afterNotice notice _ _ _ => exact (Nat.not_le_of_gt before) (notice.2.2 earlier first)
#print axioms worker1_c179p5_second_actual_notice_does_not_newly_confer

open CanonLaw.Stage4.ElectionConfirmation CanonLaw.Stage4.ElectionAcceptance in
 theorem worker1_c179p5_group_designation_without_office_election_cannot_confer
    (c : ConfirmationCase) time (noTitle : ¬ c.accepted.canonicalOfficeElection c.accepted.resultEvent c.accepted.office c.accepted.person) :
    ¬ FullOfficeByCanon179p5 c time := by
  intro acquired
  cases acquired with
  | afterNotice _ title _ _ => exact noTitle title.1
#print axioms worker1_c179p5_group_designation_without_office_election_cannot_confer

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p5_no_subsisting_election_right_blocks_acquisition
    (c : ConfirmationCase) time
    (noRight : ¬ c.rightToOfficeSubsistsAt c.accepted.resultEvent c.accepted.office c.accepted.person time) :
    ¬ FullOfficeByCanon179p5 c time := by
  intro acquired
  cases acquired with
  | afterNotice _ _ right _ => exact noRight right
#print axioms worker1_c179p5_no_subsisting_election_right_blocks_acquisition

open CanonLaw.Stage4.ElectionConfirmation in
 theorem worker1_c179p5_confirmation_unnotified_does_not_confer
    (c : ConfirmationCase) time
    (noNotice : ¬ NotifiedConfirmationByCanon179 c time) :
    ¬ FullOfficeByCanon179p5 c time :=
  unnnoticed_confirmation_cannot_confer_by_canon179p5 c time noNotice
#print axioms worker1_c179p5_confirmation_unnotified_does_not_confer

-- CIC:180:p1@reconciled
open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c180p1_possible_postulation_permission_without_actual_vote
    (c : PostulationEligibilityCase) voter receiver (eligible : ElectorMayPostulateByCanon180p1 c voter receiver)
    (none : c.election.ballotActsBy voter = []) :
    PostulableByCanon180p1 c ∧ ∀ ballot, ¬ ActualPostulatingVoteByCanon180p1 c voter receiver ballot := by
  refine ⟨⟨voter,receiver,eligible⟩,?_⟩
  intro ballot actual
  have member := actual.2.1
  rw [none] at member
  exact List.not_mem_nil member
#print axioms worker1_c180p1_possible_postulation_permission_without_actual_vote

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c180p1_without_preference_not_eligible
    (c : PostulationEligibilityCase) voter receiver
    (none : ¬ c.electorPrefers voter c.candidate c.office c.assessmentAt) :
    ¬ ElectorMayPostulateByCanon180p1 c voter receiver :=
  fun eligible => none eligible.2.2.2.2.2.2.2.1
#print axioms worker1_c180p1_without_preference_not_eligible

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c180p1_possible_but_not_customary_excluded
    (c : PostulationEligibilityCase)
    (_possible : c.dispensationPossible c.impediment c.candidate c.office c.assessmentAt)
    (unusual : ¬ c.dispensationCustomarilyGranted c.impediment c.candidate c.office c.assessmentAt) :
    ¬ PostulableByCanon180p1 c :=
  noncustomary_dispensation_blocks_canon180_postulation_route c unusual
#print axioms worker1_c180p1_possible_but_not_customary_excluded

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c180p1_applicable_contrary_law_blocks_default
    (c : PostulationEligibilityCase) law
    (contrary : c.contraryPostulationLaw law c.election.event.id c.office c.candidate c.assessmentAt) :
    ¬ PostulableByCanon180p1 c := by
  rintro ⟨voter,receiver,eligible⟩
  exact eligible.2.2.2.2.1 ⟨law,contrary⟩
#print axioms worker1_c180p1_applicable_contrary_law_blocks_default

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c180p1_actual_same_election_vote_for_same_candidate
    (c : PostulationEligibilityCase) voter receiver ballot event
    (eligible : ElectorMayPostulateByCanon180p1 c voter receiver)
    (member : ballot ∈ c.election.ballotActsBy voter)
    (postulates : c.ballotPostulates ballot c.candidate c.office)
    (linked : c.election.facts.actEvent ballot = some event)
    (occurred : c.election.facts.facts.eventOccurred event c.assessmentAt) :
    ActualPostulatingVoteByCanon180p1 c voter receiver ballot :=
  ⟨eligible,member,postulates,event,linked,occurred⟩
#print axioms worker1_c180p1_actual_same_election_vote_for_same_candidate

-- CIC:180:p2@reconciled
open CanonLaw.Stage4.PostulationProcedure CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c180p2_actual_authorized_same_transfer_express_permission
    (c : CommissionerPostulationCase)
    (authorized : AuthorizedCompromiseByCanon174p1 c.compromise.transfer)
    (commissioned : c.commissioner ∈ c.compromise.transfer.commissioners)
    (faculty : c.compromise.transfer.facultyHeldFromTransferAt c.compromise.transfer.transferAct c.commissioner
     c.compromise.transfer.college c.compromise.transfer.office c.compromise.transfer.occasion c.eligibility.assessmentAt)
    (expressed : c.expressedPostulationPower c.compromise.transfer.transferAct c.compromise.transfer.occasion c.compromise.transfer.office) :
    CommissionerPostulationAllowedByCanon180p2 c :=
  ⟨authorized,commissioned,faculty,expressed⟩
#print axioms worker1_c180p2_actual_authorized_same_transfer_express_permission

open CanonLaw.Stage4.PostulationProcedure CanonLaw.Stage4.ElectionCompromise in
 theorem worker1_c180p2_valid_election_transfer_without_express_postulation_power_excluded
    (c : CommissionerPostulationCase)
    (_authorized : AuthorizedCompromiseByCanon174p1 c.compromise.transfer)
    (noPower : ¬ c.expressedPostulationPower c.compromise.transfer.transferAct c.compromise.transfer.occasion c.compromise.transfer.office) :
    ¬ CommissionerPostulationAllowedByCanon180p2 c :=
  unexpressed_compromise_cannot_authorize_postulation c noPower
#print axioms worker1_c180p2_valid_election_transfer_without_express_postulation_power_excluded

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c180p2_permission_in_other_agreement_cannot_replace_same_agreement
    (c : CommissionerPostulationCase) other
    (_distinct : other ≠ c.compromise.transfer.transferAct)
    (_otherwise : c.expressedPostulationPower other c.compromise.transfer.occasion c.compromise.transfer.office)
    (noSamePower : ¬ c.expressedPostulationPower c.compromise.transfer.transferAct c.compromise.transfer.occasion c.compromise.transfer.office) :
    ¬ CommissionerPostulationAllowedByCanon180p2 c :=
  unexpressed_compromise_cannot_authorize_postulation c noSamePower
#print axioms worker1_c180p2_permission_in_other_agreement_cannot_replace_same_agreement

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c180p2_expired_faculty_blocks_express_permission
    (c : CommissionerPostulationCase)
    (expired : ¬ c.compromise.transfer.facultyHeldFromTransferAt c.compromise.transfer.transferAct c.commissioner
      c.compromise.transfer.college c.compromise.transfer.office c.compromise.transfer.occasion c.eligibility.assessmentAt) :
    ¬ CommissionerPostulationAllowedByCanon180p2 c :=
  fun allowed => expired allowed.2.2.1
#print axioms worker1_c180p2_expired_faculty_blocks_express_permission

-- CIC:181:p1@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p1_exact_two_thirds_in_reviewed_tally
    (c : PostulationTally) (review : c.tallyReviewComplete)
    (reading : c.readingEstablished c.reading c.election.college c.scrutiny c.office)
    (nonempty : 0 < c.denominator c.reading)
    (exactVotes : 2 * c.denominator c.reading = 3 * c.postulationBallots.length) :
    Canon181PostulationHasForce c :=
  exact_two_thirds_suffices_for_postulation c review reading nonempty exactVotes
#print axioms worker1_c181p1_exact_two_thirds_in_reviewed_tally

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p1_two_of_three_valid_but_four_cast_conditional_result
    (c : PostulationTally) (cast : c.castBallots.length = 4)
    (valid : c.validBallots.length = 3) (postulated : c.postulationBallots.length = 2) :
    Canon181ThresholdByReading c .validVotes ∧ ¬ Canon181ThresholdByReading c .castVotes := by
  unfold Canon181ThresholdByReading PostulationTally.denominator
  rw [cast,valid,postulated]
  decide
#print axioms worker1_c181p1_two_of_three_valid_but_four_cast_conditional_result

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p1_all_cast_route_exact_boundary
    (c : PostulationTally) (cast : c.castBallots.length = 3)
    (postulated : c.postulationBallots.length = 2) :
    Canon181ThresholdByReading c .castVotes := by
  change 0 < c.castBallots.length ∧ 2 * c.castBallots.length ≤ 3 * c.postulationBallots.length
  rw [cast,postulated]
  decide
#print axioms worker1_c181p1_all_cast_route_exact_boundary

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p1_below_two_thirds_fails
    (c : PostulationTally)
    (below : 3 * c.postulationBallots.length < 2 * c.denominator c.reading) :
    ¬ Canon181PostulationHasForce c :=
  below_two_thirds_cannot_force_postulation c below
#print axioms worker1_c181p1_below_two_thirds_fails

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p1_zero_denominator_does_not_have_force
    (c : PostulationTally) (zero : c.denominator c.reading = 0) :
    ¬ Canon181PostulationHasForce c := by
  intro force
  have positive := force.2.2.1
  rw [zero] at positive
  exact (Nat.lt_irrefl 0) positive
#print axioms worker1_c181p1_zero_denominator_does_not_have_force

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p1_actual_vote_for_other_candidate_cannot_enter_numerator
    (c : PostulationTally) ballot
    (wrong : ¬ c.effectivePostulationVoteFor ballot c.scrutiny c.office c.candidate) :
    ballot ∉ c.postulationBallots :=
  fun member => wrong ((c.postulationExactly ballot).mp member).2
#print axioms worker1_c181p1_actual_vote_for_other_candidate_cannot_enter_numerator

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p1_unknown_reading_cannot_assert_legal_force
    (c : PostulationTally)
    (unknown : ¬ c.readingEstablished c.reading c.election.college c.scrutiny c.office) :
    ¬ Canon181PostulationHasForce c := fun force => unknown force.2.1
#print axioms worker1_c181p1_unknown_reading_cannot_assert_legal_force

-- CIC:181:p2@reconciled
open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p2_explicit_or_equivalent_postulation_wording_effect
    (c : PostulationVoteCase) (words : c.formula = .postulate ∨ c.formula = .equivalentPostulate) :
    Canon181FormulaEffect c .postulation := .expressPostulation words
#print axioms worker1_c181p2_explicit_or_equivalent_postulation_wording_effect

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p2_alternative_with_reviewed_absence_elects
    (c : PostulationVoteCase) (words : c.formula = .electOrPostulate ∨ c.formula = .equivalentAlternative)
    (complete : c.impedimentReviewComplete)
    (none : ¬ c.impedimentPreventsElection c.proposed c.vote.election.event.id c.office c.castAt) :
    Canon181FormulaEffect c .election := .alternativeElection words complete none
#print axioms worker1_c181p2_alternative_with_reviewed_absence_elects

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p2_alternative_with_actual_impediment_postulates
    (c : PostulationVoteCase) (words : c.formula = .electOrPostulate ∨ c.formula = .equivalentAlternative)
    (blocked : c.impedimentPreventsElection c.proposed c.vote.election.event.id c.office c.castAt) :
    Canon181FormulaEffect c .postulation := .alternativePostulation words blocked
#print axioms worker1_c181p2_alternative_with_actual_impediment_postulates

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p2_incomplete_impediment_review_cannot_elect_by_alternative
    (c : PostulationVoteCase) (unknown : ¬ c.impedimentReviewComplete) :
    ¬ Canon181FormulaEffect c .election := by
  intro effect
  cases effect with
  | alternativeElection _ review _ => exact unknown review
#print axioms worker1_c181p2_incomplete_impediment_review_cannot_elect_by_alternative

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p2_wrong_wording_does_not_supply_postulation_effect
    (c : PostulationVoteCase) (wrong : c.formula = .other) :
    ¬ Canon181FormulaEffect c .postulation := by
  intro effect
  cases effect with
  | expressPostulation words =>
    rcases words with exactWord | equivalent
    · rw [wrong] at exactWord
      cases exactWord
    · rw [wrong] at equivalent
      cases equivalent
  | alternativePostulation words _ =>
    rcases words with exactWord | equivalent
    · rw [wrong] at exactWord
      cases exactWord
    · rw [wrong] at equivalent
      cases equivalent
#print axioms worker1_c181p2_wrong_wording_does_not_supply_postulation_effect

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p2_correct_formula_does_not_validate_coerced_ballot
    (c : PostulationVoteCase) (words : c.formula = .postulate)
    (coerced : Canon172CoercedChoice c.vote) :
    Canon181FormulaEffect c .postulation ∧ ¬ EffectivePostulationVoteByCanon181p2 c :=
  ⟨.expressPostulation (Or.inl words),fun effective => effective.2.1.2.1 coerced⟩
#print axioms worker1_c181p2_correct_formula_does_not_validate_coerced_ballot

open CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c181p2_actual_credited_postulation_vote_requires_same_candidate_and_effect
    (c : PostulationTally) ballot (member : ballot ∈ c.postulationBallots) :
    ∃ v, c.voteCaseFor ballot = some v ∧ v.proposed = c.candidate ∧ EffectivePostulationVoteByCanon181p2 v := by
  obtain ⟨_,v,caseFor,_,_,same,effect⟩ := (c.postulationExactly ballot).mp member
  exact ⟨v,caseFor,same,effect⟩
#print axioms worker1_c181p2_actual_credited_postulation_vote_requires_same_candidate_and_effect

-- CIC:182:p1@reconciled
open CanonLaw.Stage4.PostulationProcedure CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c182p1_actual_postulation_triggers_duty_without_submission
    (c : PostulationCase) (tally : Canon181PostulationHasForce c.tally)
    (role : c.presiderAt c.presider c.election.college c.postulationAt)
    (none : ∀ act time receiver, ¬ ActualSubmissionByCanon182p1 c act receiver time) :
    PostulationSubmissionDutyByCanon182p1 c ∧ ¬ TimelySubmissionByCanon182p1 c := by
  refine ⟨⟨tally,role⟩,?_⟩
  rintro ⟨act,time,receiver,actual,_,_⟩
  exact none act time receiver actual
#print axioms worker1_c182p1_actual_postulation_triggers_duty_without_submission

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p1_confirming_authority_without_dispensing_power_separate_duty
    (c : PostulationCase) act time receiver
    (actual : ActualSubmissionByCanon182p1 c act receiver time)
    (required : ConfirmationRequiredForPostulation c time)
    (canConfirm : c.competentToConfirm receiver c.office c.election.event.id time)
    (review : c.dispensationCompetenceReviewComplete receiver time)
    (cannotDispense : ¬ c.competentToDispense receiver c.impediment c.candidate c.office time)
    (within : c.submissionClock.withinDays time 8)
    (notYet : ¬ SuperiorDispensationPetitionFulfilledByCanon182p1 c receiver time) :
    TimelySubmissionByCanon182p1 c ∧ SuperiorDispensationPetitionDutyByCanon182p1 c receiver time ∧
    ¬ SuperiorDispensationPetitionFulfilledByCanon182p1 c receiver time :=
  ⟨⟨act,time,receiver,actual,Or.inl ⟨required,canConfirm⟩,within⟩,⟨⟨act,actual⟩,required,canConfirm,review,cannotDispense⟩,notYet⟩
#print axioms worker1_c182p1_confirming_authority_without_dispensing_power_separate_duty

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p1_no_confirmation_direct_dispensing_authority
    (c : PostulationCase) receiver time (review : c.confirmationRequirementReviewComplete)
    (notRequired : ¬ ConfirmationRequiredForPostulation c time)
    (canDispense : c.competentToDispense receiver c.impediment c.candidate c.office time) :
    CorrectRecipientByCanon182p1 c receiver time :=
  Or.inr ⟨review,notRequired,canDispense⟩
#print axioms worker1_c182p1_no_confirmation_direct_dispensing_authority

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p1_wrong_receiver_cannot_be_timely
    (c : PostulationCase)
    (wrong : ∀ act time receiver, ActualSubmissionByCanon182p1 c act receiver time → ¬ CorrectRecipientByCanon182p1 c receiver time) :
    ¬ TimelySubmissionByCanon182p1 c := wrong_recipient_blocks_canon182_submission c wrong
#print axioms worker1_c182p1_wrong_receiver_cannot_be_timely

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p1_late_actual_submission_does_not_satisfy
    (c : PostulationCase)
    (late : ∀ act receiver time, ActualSubmissionByCanon182p1 c act receiver time →
      8 * 24 * c.submissionClock.ticksPerHour ≤ c.submissionClock.counted time) :
    ¬ TimelySubmissionByCanon182p1 c := by
  rintro ⟨act,time,receiver,actual,_,within⟩
  exact (Nat.not_lt_of_ge (late act receiver time actual)) within.2.2.2
#print axioms worker1_c182p1_late_actual_submission_does_not_satisfy

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p1_actual_wrong_presider_no_submission
    (c : PostulationCase) act receiver time
    (wrong : ¬ c.presiderAt c.presider c.election.college time) :
    ¬ ActualSubmissionByCanon182p1 c act receiver time :=
  fun actual => wrong actual.2.2.1
#print axioms worker1_c182p1_actual_wrong_presider_no_submission

-- CIC:182:p2@reconciled
open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p2_still_open_deadline_prevents_nullity
    (c : PostulationCase) (openPeriod : c.submissionClock.withinDays c.assessmentAt 8) :
    ¬ NullPostulationByCanon182p2 c :=
  fun nullPostulation => (Nat.not_lt_of_ge nullPostulation.2.1.2.2.2) openPeriod.2.2.2
#print axioms worker1_c182p2_still_open_deadline_prevents_nullity

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p2_full_elapsed_reviewed_no_correct_submission_null_and_forfeiture
    (c : PostulationCase) (duty : PostulationSubmissionDutyByCanon182p1 c)
    (elapsed : c.submissionClock.elapsedDays c.assessmentAt 8)
    (review : c.submissionReviewComplete) (competenceReview : c.recipientClassificationComplete)
    (none : ¬ TimelySubmissionByCanon182p1 c)
    (proofReview : c.failureProofReviewComplete) (noExcuse : ¬ ∃ cause, PresiderFailureProvedByCanon182p2 c cause) :
    NullPostulationByCanon182p2 c ∧ CollegeLosesRightByCanon182p2 c :=
  ⟨⟨duty,elapsed,review,competenceReview,none⟩,⟨⟨duty,elapsed,review,competenceReview,none⟩,proofReview,noExcuse⟩⟩
#print axioms worker1_c182p2_full_elapsed_reviewed_no_correct_submission_null_and_forfeiture

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p2_all_three_proved_excuses_exclude_forfeiture_not_nullity
    (c : PostulationCase) cause (nullPostulation : NullPostulationByCanon182p2 c)
    (proved : PresiderFailureProvedByCanon182p2 c cause) :
    NullPostulationByCanon182p2 c ∧ ¬ CollegeLosesRightByCanon182p2 c :=
  ⟨late_postulation_remains_null_despite_proved_excuse c nullPostulation ⟨cause,proved⟩,
    fun lost => lost.2.2 ⟨cause,proved⟩⟩
#print axioms worker1_c182p2_all_three_proved_excuses_exclude_forfeiture_not_nullity

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p2_incomplete_excuse_survey_does_not_deprive_college
    (c : PostulationCase) (incomplete : ¬ c.failureProofReviewComplete) :
    ¬ CollegeLosesRightByCanon182p2 c := fun lost => incomplete lost.2.1
#print axioms worker1_c182p2_incomplete_excuse_survey_does_not_deprive_college

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p2_deprivation_both_rights_only_same_body_and_occasion
    (c : PostulationCase) (lost : CollegeLosesRightByCanon182p2 c) :
    CollegeLosesSpecifiedRightByCanon182p2 c c.election.college c.election.event.id .election ∧
    CollegeLosesSpecifiedRightByCanon182p2 c c.election.college c.election.event.id .postulation :=
  ⟨⟨lost,rfl,rfl⟩,⟨lost,rfl,rfl⟩⟩
#print axioms worker1_c182p2_deprivation_both_rights_only_same_body_and_occasion

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p2_other_occasion_does_not_lose_right
    (c : PostulationCase) body occasion kind (other : occasion ≠ c.election.event.id) :
    ¬ CollegeLosesSpecifiedRightByCanon182p2 c body occasion kind :=
  fun loss => other loss.2.2
#print axioms worker1_c182p2_other_occasion_does_not_lose_right

-- CIC:182:p3@reconciled
open CanonLaw.Stage4.PostulationProcedure CanonLaw.Stage4.ElectionBasics in
 theorem worker1_c182p3_valid_tally_timely_transmission_still_no_acquired_right
    (c : PostulationCase) (_tally : Canon181PostulationHasForce c.tally) (_timely : TimelySubmissionByCanon182p1 c)
    (right : CanonLaw.Stage4.Pilot98.RightId) :
    ¬ RightFromPostulationAloneByCanon182p3 c right :=
  postulation_alone_confers_no_office_right c right
#print axioms worker1_c182p3_valid_tally_timely_transmission_still_no_acquired_right

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p3_competent_admission_authority_not_bound_by_mere_postulation
    (c : PostulationCase) authority time
    (competent : c.competentToAdmitAt authority c.postulationAct c.election.event.id c.office c.candidate time) :
    AuthorityNotObligedToAdmitByCanon182p3 c authority time :=
  mere_postulation_does_not_bind_competent_authority_to_admit c authority time competent
#print axioms worker1_c182p3_competent_admission_authority_not_bound_by_mere_postulation

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p3_wrong_authority_not_competent_discretion_route
    (c : PostulationCase) authority time
    (wrong : ¬ c.competentToAdmitAt authority c.postulationAct c.election.event.id c.office c.candidate time) :
    ¬ AuthorityNotObligedToAdmitByCanon182p3 c authority time := fun route => wrong route.1
#print axioms worker1_c182p3_wrong_authority_not_competent_discretion_route

-- CIC:182:p4@reconciled
open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p4_actual_same_authority_consent_permits_without_revocation
    (c : PostulationCase) send sentAt receiver presentation presentedAt consent consentedAt
    (made : PostulationMadeToAuthorityByCanon182p4 c send sentAt receiver presentation presentedAt)
    (given : ActualRevocationConsentByCanon182p4 c receiver consent consentedAt)
    (after : presentedAt.tick ≤ consentedAt.tick)
    (none : ∀ act time, ¬ ActualConsentedRevocationByCanon182p4 c act time) :
    RevocationPermittedByCanon182p4 c ∧ ¬ ∃ act time, ActualConsentedRevocationByCanon182p4 c act time :=
  ⟨⟨send,sentAt,receiver,presentation,presentedAt,consent,consentedAt,made,given,after⟩,by
    rintro ⟨act,time,actual⟩
    exact none act time actual⟩
#print axioms worker1_c182p4_actual_same_authority_consent_permits_without_revocation

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p4_postulation_made_no_consented_revocation_prohibited
    (c : PostulationCase) send sentAt receiver presentation presentedAt time
    (made : PostulationMadeToAuthorityByCanon182p4 c send sentAt receiver presentation presentedAt)
    (before : presentedAt.tick ≤ time.tick) (review : c.consentReviewComplete time)
    (assessed : time.tick ≤ c.assessmentAt.tick)
    (none : ¬ ∃ consent consentedAt, ActualRevocationConsentByCanon182p4 c receiver consent consentedAt ∧ consentedAt.tick ≤ time.tick) :
    RevocationWithoutConsentForbiddenByCanon182p4 c receiver time :=
  ⟨⟨send,sentAt,presentation,presentedAt,made,before⟩,review,assessed,none⟩
#print axioms worker1_c182p4_postulation_made_no_consented_revocation_prohibited

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p4_consent_for_wrong_postulation_not_legal_route
    (c : PostulationCase)
    (wrong : ∀ consent receiver, ¬ c.authorityConsentsToRevocation consent receiver c.postulationAct c.election.college c.election.event.id c.office) :
    ¬ RevocationPermittedByCanon182p4 c := by
  apply unconsented_postulation_revocation_is_unavailable
  intro receiver consent time actual
  exact wrong consent receiver actual.2.2.2.1
#print axioms worker1_c182p4_consent_for_wrong_postulation_not_legal_route

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p4_consent_after_revocation_cannot_validate_same_act
    (c : PostulationCase) act time
    (later : ∀ receiver consent consentedAt, ActualRevocationConsentByCanon182p4 c receiver consent consentedAt → time.tick < consentedAt.tick) :
    ¬ ActualConsentedRevocationByCanon182p4 c act time := by
  intro actual
  obtain ⟨send,sentAt,receiver,presentation,presentedAt,consent,consentedAt,made,given,after,before⟩ := actual.2.2.2.2
  exact (Nat.not_le_of_gt (later receiver consent consentedAt given)) before
#print axioms worker1_c182p4_consent_after_revocation_cannot_validate_same_act

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c182p4_unauthorized_electoral_body_act_cannot_revoke
    (c : PostulationCase) act time
    (wrong : ¬ c.authorizedElectoralBodyAct act c.election.college c.election.event.id time) :
    ¬ ActualConsentedRevocationByCanon182p4 c act time := fun actual => wrong actual.2.1
#print axioms worker1_c182p4_unauthorized_electoral_body_act_cannot_revoke

-- CIC:183:p1@reconciled
open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p1_actual_competent_nonadmission_returns_original_electoral_right
    (c : PostulationCase) act time
    (actual : ActualDispositionByCanon183 c act time .notAdmitted) :
    ElectoralRightReturnsToByCanon183p1 c c.election.college c.election.event.id :=
  ⟨competent_nonadmission_returns_right_to_college c ⟨act,time,actual⟩,rfl,rfl⟩
#print axioms worker1_c183p1_actual_competent_nonadmission_returns_original_electoral_right

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p1_still_no_final_decision_does_not_return
    (c : PostulationCase) (none : ∀ act time, ¬ ActualDispositionByCanon183 c act time .notAdmitted) :
    ¬ ElectoralRightReturnsByCanon183p1 c := by
  intro returned
  cases returned with
  | denied decision =>
    obtain ⟨act,time,actual⟩ := decision
    exact none act time actual
#print axioms worker1_c183p1_still_no_final_decision_does_not_return

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p1_incompetent_authority_cannot_trigger_return
    (c : PostulationCase)
    (wrong : ∀ time, ¬ c.competentToAdmitAt c.authority c.postulationAct c.election.event.id c.office c.candidate time) :
    ¬ NotAdmittedByCanon183p1 c := by
  rintro ⟨act,time,actual⟩
  exact wrong time actual.2.2.1
#print axioms worker1_c183p1_incompetent_authority_cannot_trigger_return

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p1_return_does_not_attach_to_different_group
    (c : PostulationCase) body occasion (other : body ≠ c.election.college) :
    ¬ ElectoralRightReturnsToByCanon183p1 c body occasion :=
  fun returned => other returned.2.1
#print axioms worker1_c183p1_return_does_not_attach_to_different_group

-- CIC:183:p2@reconciled
open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p2_admission_without_notice_has_duty_but_no_loss_effect
    (c : PostulationCase) (admitted : AdmittedByCanon183p2 c)
    (none : ¬ AdmittedAndNotifiedByCanon183p2 c) :
    AdmissionNotificationDutyByCanon183p2 c ∧ ¬ AdmittedPostulationWithoutEffectByCanon183p2 c := by
  refine ⟨admitted,?_⟩
  rintro ⟨⟨admission,atTime,notice,noticeTime,first,_,_⟩,_,_⟩
  exact none ⟨admission,atTime,notice,noticeTime,first.1⟩
#print axioms worker1_c183p2_admission_without_notice_has_duty_but_no_loss_effect

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p2_timely_refusal_is_response_not_silence
    (c : PostulationCase) admission act time
    (refused : TimelyPostulationResponseActByCanon183p2 c admission act .rejects time) :
    TimelyResponseByCanon183p2 c ∧ ¬ AdmittedPostulationWithoutEffectByCanon183p2 c :=
  ⟨⟨admission,act,.rejects,time,refused⟩,fun ineffective => ineffective.2.2 ⟨admission,act,.rejects,time,refused⟩⟩
#print axioms worker1_c183p2_timely_refusal_is_response_not_silence

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p2_eight_useful_days_still_open_no_ineffectiveness
    (c : PostulationCase) (within : c.responseClock.withinDays c.assessmentAt 8) :
    ¬ AdmittedPostulationWithoutEffectByCanon183p2 c := by
  rintro ⟨⟨admission,admittedAt,notice,receipt,first,start,elapsed⟩,_,_⟩
  exact (Nat.not_lt_of_ge elapsed.2.2.2) within.2.2.2
#print axioms worker1_c183p2_eight_useful_days_still_open_no_ineffectiveness

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p2_elapsed_complete_silence_no_effect
    (c : PostulationCase) admission admittedAt notice receipt
    (first : FirstReceivedAdmissionNoticeByCanon183p2 c admission admittedAt notice receipt)
    (start : c.responseClock.start = receipt) (elapsed : c.responseClock.elapsedDays c.assessmentAt 8)
    (complete : c.responseSurveyComplete) (silent : ¬ TimelyResponseByCanon183p2 c) :
    AdmittedPostulationWithoutEffectByCanon183p2 c :=
  ⟨⟨admission,admittedAt,notice,receipt,first,start,elapsed⟩,complete,silent⟩
#print axioms worker1_c183p2_elapsed_complete_silence_no_effect

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p2_repeat_notice_cannot_reset_response_clock
    (c : PostulationCase) firstAdmission firstDecision earlier earlierTime nextAdmission nextDecision later laterTime
    (received : ActualReceivedAdmissionNoticeByCanon183p2 c firstAdmission firstDecision earlier earlierTime)
    (laterDate : earlierTime.tick < laterTime.tick) :
    ¬ FirstReceivedAdmissionNoticeByCanon183p2 c nextAdmission nextDecision later laterTime := by
  intro first
  exact (Nat.not_le_of_gt laterDate) (first.2.2 firstAdmission firstDecision earlier earlierTime received)
#print axioms worker1_c183p2_repeat_notice_cannot_reset_response_clock

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p2_wrong_presider_response_no_timely_acceptance
    (c : PostulationCase)
    (wrong : ∀ admission act chair time,
      c.communicatesPostulationResponse act admission c.postulationAct c.candidate chair c.office .accepts →
      ¬ c.presiderAt chair c.election.college time) :
    ¬ TimelyAcceptanceByCanon183p2 c := by
  rintro ⟨admission,act,time,actual,clock⟩
  obtain ⟨event,chair,_,_,_,role,communicated,_⟩ := actual
  exact wrong admission act chair time communicated role
#print axioms worker1_c183p2_wrong_presider_response_no_timely_acceptance

-- CIC:183:p3@reconciled
open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p3_first_timely_same_admission_acceptance_immediately_full_office
    (c : PostulationCase) admission act time
    (first : FirstTimelyAcceptanceByCanon183p3 c admission act time)
    (title : AdmittedOfficePostulationTitleByCanon183p3 c admission time) :
    FullOfficeByCanon183p3 c time :=
  admitted_postulation_accepted_on_time_confers_full_office c time admission act first title
#print axioms worker1_c183p3_first_timely_same_admission_acceptance_immediately_full_office

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p3_admitted_notified_without_acceptance_no_full_office
    (c : PostulationCase) time (_notified : AdmittedAndNotifiedByCanon183p2 c)
    (none : ¬ TimelyAcceptanceByCanon183p2 c) :
    ¬ FullOfficeByCanon183p3 c time := by
  intro acquired
  cases acquired with
  | accepted admission act first _ => exact none ⟨admission,act,time,first.1⟩
#print axioms worker1_c183p3_admitted_notified_without_acceptance_no_full_office

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p3_inoperative_admission_cannot_confer_office
    (c : PostulationCase) time
    (none : ∀ admission, ¬ c.admissionOperativeAt admission c.postulationAct c.impediment c.office c.candidate time) :
    ¬ FullOfficeByCanon183p3 c time := by
  intro acquired
  cases acquired with
  | accepted admission _ _ title => exact none admission title.2
#print axioms worker1_c183p3_inoperative_admission_cannot_confer_office

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p3_earlier_timely_acceptance_blocks_second_acquisition
    (c : PostulationCase) admission act earlier later
    (acceptedEarlier : TimelyPostulationResponseActByCanon183p2 c admission act .accepts earlier)
    (before : earlier.tick < later.tick) : ¬ FullOfficeByCanon183p3 c later := by
  intro acquired
  cases acquired with
  | accepted _ _ first _ => exact (Nat.not_le_of_gt before) (first.2.2 admission act earlier acceptedEarlier)
#print axioms worker1_c183p3_earlier_timely_acceptance_blocks_second_acquisition

open CanonLaw.Stage4.PostulationProcedure in
 theorem worker1_c183p3_nonoffice_postulation_not_canonical_provision
    (c : PostulationCase) time
    (notOffice : ¬ c.canonicalOfficePostulation c.postulationAct c.election.event.id c.office c.candidate) :
    ¬ FullOfficeByCanon183p3 c time := by
  intro acquired
  cases acquired with
  | accepted _ _ _ title => exact notOffice title.1
#print axioms worker1_c183p3_nonoffice_postulation_not_canonical_provision

-- CIC:184:p1@reconciled
open CanonLaw.Stage4.OfficeLossRoutes CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c184p1_effective_term_notice_exact_tenure_and_office
    (loss : OfficeLossEffectCase) (c : OfficeExpiryCase)
    (person : c.person = loss.holder) (office : c.office = loss.office) (facts : c.facts = loss.facts)
    (term : c.reason = .term) (tenure : c.tenure = loss.tenure)
    (effective : ∃ act, FirstWrittenExpiryNoticeByCanon186 c act loss.lossEvent.id loss.lossEvent.occurredAt)
    (ground : EffectiveOfficeLossGroundByCanon184p1 loss .expiredTerm) :
    OfficeLostByCanon184p1 loss .expiredTerm :=
  communicated_term_expiry_loses_identified_office loss c person office facts term tenure effective ground
#print axioms worker1_c184p1_effective_term_notice_exact_tenure_and_office

open CanonLaw.Stage4.OfficeLossRoutes CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c184p1_effective_age_notice_is_distinct_route
    (loss : OfficeLossEffectCase) (c : OfficeExpiryCase)
    (person : c.person = loss.holder) (office : c.office = loss.office) (facts : c.facts = loss.facts)
    (age : c.reason = .age) (tenure : c.tenure = loss.tenure)
    (effective : ∃ act, FirstWrittenExpiryNoticeByCanon186 c act loss.lossEvent.id loss.lossEvent.occurredAt)
    (ground : EffectiveOfficeLossGroundByCanon184p1 loss .attainedLegalAge) :
    OfficeLostByCanon184p1 loss .attainedLegalAge :=
  .attainedLegalAge c person office facts age tenure effective ground
#print axioms worker1_c184p1_effective_age_notice_is_distinct_route

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c184p1_any_route_requires_actual_effect_of_same_tenure
    (loss : OfficeLossEffectCase) ground (missing : ¬ EffectiveOfficeLossGroundByCanon184p1 loss ground) :
    ¬ OfficeLostByCanon184p1 loss ground := by
  intro lost
  cases lost with
  | expiredTerm _ _ _ _ _ _ _ actual => exact missing actual
  | attainedLegalAge _ _ _ _ _ _ _ actual => exact missing actual
  | resignation _ _ _ _ _ _ _ actual => exact missing actual
  | transfer _ _ _ _ _ _ _ actual => exact missing actual
  | removal _ _ _ _ _ _ _ actual => exact missing actual
  | privation _ _ _ _ _ _ _ actual => exact missing actual
#print axioms worker1_c184p1_any_route_requires_actual_effect_of_same_tenure

open CanonLaw.Stage4.OfficeLossRoutes CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c184p1_resignation_requires_linked_same_act_effect
    (loss : OfficeLossEffectCase) (c : OfficeResignationProcedure)
    (holder : c.holder = loss.holder) (office : c.office = loss.office) (facts : c.facts = loss.facts.facts)
    (tenure : c.actualResignation.tenure = loss.tenure) (traces : loss.lossTracesToAct loss.lossEvent.id c.resignationAct)
    (effective : EffectByCanon189p3 c loss.lossEvent.occurredAt)
    (ground : EffectiveOfficeLossGroundByCanon184p1 loss .resignation) :
    OfficeLostByCanon184p1 loss .resignation :=
  effective_resignation_loses_same_office loss c holder office facts tenure traces effective ground
#print axioms worker1_c184p1_resignation_requires_linked_same_act_effect

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c184p1_no_effective_privation_route_without_recognized_loss
    (loss : OfficeLossEffectCase) (none : ¬ EffectiveOfficeLossGroundByCanon184p1 loss .privation) :
    ¬ OfficeLostByCanon184p1 loss .privation := by
  intro lost
  cases lost with
  | privation _ _ _ _ _ _ _ actual => exact none actual
#print axioms worker1_c184p1_no_effective_privation_route_without_recognized_loss

-- CIC:184:p2@reconciled
open CanonLaw.Stage4.OfficeContinuity in
 theorem worker1_c184p2_actual_grantor_right_expiry_no_applicable_exception
    (c : GrantorExpiryCase) (complete : c.exceptionSurveyComplete)
    (none : ¬ ApplicableLossExceptionByCanon184p2 c) :
    NotLostByGrantorExpiryByCanon184p2 c :=
  grantor_authority_expiry_alone_does_not_end_office c complete none
#print axioms worker1_c184p2_actual_grantor_right_expiry_no_applicable_exception

open CanonLaw.Stage4.OfficeContinuity in
 theorem worker1_c184p2_any_applicable_same_tenure_exception_blocks_default
    (c : GrantorExpiryCase) law
    (otherwise : c.lawProvidesLossFromExpiry law c.tenure c.grantorAuthorityRight c.authorityExpiry.id c.holder c.office c.authorityExpiry.occurredAt) :
    ¬ NotLostByGrantorExpiryByCanon184p2 c :=
  express_law_exception_blocks_canon184_default_continuity c law otherwise
#print axioms worker1_c184p2_any_applicable_same_tenure_exception_blocks_default

open CanonLaw.Stage4.OfficeContinuity in
 theorem worker1_c184p2_incomplete_exception_survey_no_default
    (c : GrantorExpiryCase) (incomplete : ¬ c.exceptionSurveyComplete) :
    ¬ NotLostByGrantorExpiryByCanon184p2 c := by
  intro continuity
  cases continuity with
  | default review _ => exact incomplete review
#print axioms worker1_c184p2_incomplete_exception_survey_no_default

open CanonLaw.Stage4.OfficeContinuity in
 theorem worker1_c184p2_exception_for_other_tenure_does_not_force_same_scope
    (c : GrantorExpiryCase) law otherTenure
    (_different : otherTenure ≠ c.tenure)
    (_other : c.lawProvidesLossFromExpiry law otherTenure c.grantorAuthorityRight c.authorityExpiry.id c.holder c.office c.authorityExpiry.occurredAt)
    (complete : c.exceptionSurveyComplete) (none : ¬ ApplicableLossExceptionByCanon184p2 c) :
    NotLostByGrantorExpiryByCanon184p2 c :=
  grantor_authority_expiry_alone_does_not_end_office c complete none
#print axioms worker1_c184p2_exception_for_other_tenure_does_not_force_same_scope

-- CIC:184:p3@reconciled
open CanonLaw.Stage4.OfficeContinuity in
 theorem worker1_c184p3_due_right_holder_actual_prompt_notice_required
    (c : OfficeLossPublicityCase) p time
    (satisfied : Canon184PromptNoticeDutySatisfied c)
    (right : PromptNoticeOwedByCanon184p3 c p)
    (earliest : EarliestFeasibleNotice c p time) (due : time.tick ≤ c.assessmentAt.tick) :
    ActualNoticeOfEffectiveLossByCanon184p3 c p time :=
  every_provision_right_holder_must_receive_prompt_notice c satisfied p right time earliest due
#print axioms worker1_c184p3_due_right_holder_actual_prompt_notice_required

open CanonLaw.Stage4.OfficeContinuity in
 theorem worker1_c184p3_duty_independent_missing_actual_notice_to_one
    (c : OfficeLossPublicityCase) p time
    (right : PromptNoticeOwedByCanon184p3 c p)
    (earliest : EarliestFeasibleNotice c p time) (due : time.tick ≤ c.assessmentAt.tick)
    (missing : ¬ ActualNoticeOfEffectiveLossByCanon184p3 c p time) :
    PromptNoticeOwedByCanon184p3 c p ∧ ¬ Canon184PromptNoticeDutySatisfied c :=
  ⟨right,missing_notice_to_one_right_holder_violates_canon184p3 c p right time earliest due missing⟩
#print axioms worker1_c184p3_duty_independent_missing_actual_notice_to_one

open CanonLaw.Stage4.OfficeContinuity in
 theorem worker1_c184p3_actual_notice_of_other_tenure_not_fulfilled
    (c : OfficeLossPublicityCase) p time
    (wrong : ∀ notice, ¬ c.madeLossKnownTo notice c.loss.id c.tenure c.holder c.office p) :
    ¬ ActualNoticeOfEffectiveLossByCanon184p3 c p time := by
  rintro ⟨notice,_,made,_,_⟩
  exact wrong notice made
#print axioms worker1_c184p3_actual_notice_of_other_tenure_not_fulfilled

open CanonLaw.Stage4.OfficeContinuity in
 theorem worker1_c184p3_incomplete_feasibility_review_blocks_compliance
    (c : OfficeLossPublicityCase) p (right : PromptNoticeOwedByCanon184p3 c p)
    (unknown : ¬ c.feasibilityReviewComplete p c.assessmentAt) :
    ¬ Canon184PromptNoticeDutySatisfied c :=
  fun met => unknown (met p ((c.completeRoster p).mp right)).1
#print axioms worker1_c184p3_incomplete_feasibility_review_blocks_compliance

open CanonLaw.Stage4.OfficeContinuity in
 theorem worker1_c184p3_no_actual_earliest_due_opportunity_yet_compatible_with_duty
    (c : OfficeLossPublicityCase)
    (review : ∀ p ∈ c.rightHolders, c.feasibilityReviewComplete p c.assessmentAt)
    (future : ∀ p ∈ c.rightHolders, ∀ time, EarliestFeasibleNotice c p time → c.assessmentAt.tick < time.tick) :
    Canon184PromptNoticeDutySatisfied c := by
  intro p member
  refine ⟨review p member,?_⟩
  intro time earliest due
  exact False.elim ((Nat.not_le_of_gt (future p member time earliest)) due)
#print axioms worker1_c184p3_no_actual_earliest_due_opportunity_yet_compatible_with_duty

-- CIC:185:main@reconciled
open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c185_exact_age_caused_office_loss_allows_title
    (c : EmeritusCase) (age : c.dueToAge c.loss.id c.tenure c.person c.office) :
    MayConferEmeritusByCanon185 c :=
  age_related_office_loss_allows_emeritus_title c age
#print axioms worker1_c185_exact_age_caused_office_loss_allows_title

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c185_actual_accepted_resignation_causing_same_tenure_loss_eligible
    (c : EmeritusCase) resignation acceptance
    (actual : ActualAcceptedResignationCausingLossByCanon185 c resignation acceptance) :
    MayConferEmeritusByCanon185 c := .acceptedResignation resignation acceptance actual
#print axioms worker1_c185_actual_accepted_resignation_causing_same_tenure_loss_eligible

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c185_other_tenure_acceptance_does_not_qualify
    (c : EmeritusCase) resignation acceptance
    (wrong : ¬ c.resignationOf resignation c.tenure c.person c.office) :
    ¬ ActualAcceptedResignationCausingLossByCanon185 c resignation acceptance := by
  rintro ⟨rEvent,rTime,aEvent,aTime,authority,_,_,_,same,_,_,_,_,_,_,_,_⟩
  exact wrong same
#print axioms worker1_c185_other_tenure_acceptance_does_not_qualify

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c185_acceptance_after_loss_does_not_establish_eligibility_route
    (c : EmeritusCase) resignation acceptance
    (late : ∀ event time, c.facts.actEvent acceptance = some event →
      c.facts.facts.eventOccurred event time → c.loss.occurredAt.tick < time.tick) :
    ¬ ActualAcceptedResignationCausingLossByCanon185 c resignation acceptance := by
  rintro ⟨rEvent,rTime,aEvent,aTime,authority,_,_,_,_,linked,occurred,_,_,_,_,_,beforeLoss⟩
  exact (Nat.not_le_of_gt (late aEvent aTime linked occurred)) beforeLoss
#print axioms worker1_c185_acceptance_after_loss_does_not_establish_eligibility_route

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c185_neither_age_nor_actual_accepted_resignation_no_title_route
    (c : EmeritusCase) (notAge : ¬ c.dueToAge c.loss.id c.tenure c.person c.office)
    (none : ∀ resignation acceptance, ¬ ActualAcceptedResignationCausingLossByCanon185 c resignation acceptance) :
    ¬ MayConferEmeritusByCanon185 c :=
  unaccepted_resignation_alone_does_not_allow_emeritus c notAge none
#print axioms worker1_c185_neither_age_nor_actual_accepted_resignation_no_title_route

-- CIC:186:main@reconciled
open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c186_term_expired_without_actual_written_notice_no_effect
    (c : OfficeExpiryCase) time (_term : Canon186ExpiryGround c time)
    (none : ∀ act event, ¬ ActualWrittenExpiryCommunicationByCanon186 c act event time) :
    ¬ OfficeLossEffectiveAtByCanon186 c time :=
  no_notice_no_canon186_term_or_age_effect c time none
#print axioms worker1_c186_term_expired_without_actual_written_notice_no_effect

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c186_first_actual_written_notice_is_exact_effect_time
    (c : OfficeExpiryCase) act event time
    (first : FirstWrittenExpiryNoticeByCanon186 c act event time) :
    OfficeLossEffectiveAtByCanon186 c time :=
  compliant_notice_effects_term_or_age_loss c act event time first
#print axioms worker1_c186_first_actual_written_notice_is_exact_effect_time

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c186_unrelated_written_notice_does_not_effect_loss
    (c : OfficeExpiryCase) act event time
    (_written : c.written act)
    (wrong : ¬ c.communicatesExpiryLoss act c.tenure c.person c.office c.reason) :
    ¬ ActualWrittenExpiryCommunicationByCanon186 c act event time := fun actual => wrong actual.2.2.2.2.2.1
#print axioms worker1_c186_unrelated_written_notice_does_not_effect_loss

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c186_notice_before_expiry_ground_insufficient
    (c : OfficeExpiryCase) act event time
    (notYet : ¬ Canon186ExpiryGround c time) :
    ¬ ActualWrittenExpiryCommunicationByCanon186 c act event time := fun actual => notYet actual.2.2.2.2.2.2.1
#print axioms worker1_c186_notice_before_expiry_ground_insufficient

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c186_repeat_later_notice_cannot_newly_effect_loss
    (c : OfficeExpiryCase) act event earlier later
    (firstWritten : ActualWrittenExpiryCommunicationByCanon186 c act event earlier)
    (laterDate : earlier.tick < later.tick) : ¬ OfficeLossEffectiveAtByCanon186 c later := by
  rintro ⟨other,otherEvent,first⟩
  exact (Nat.not_le_of_gt laterDate) (first.2.2 act event earlier firstWritten)
#print axioms worker1_c186_repeat_later_notice_cannot_newly_effect_loss

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c186_oral_notice_no_effect
    (c : OfficeExpiryCase) time (oral : ∀ act, ¬ c.written act) :
    ¬ OfficeLossEffectiveAtByCanon186 c time :=
  oral_notice_cannot_effect_canon186_loss c time oral
#print axioms worker1_c186_oral_notice_no_effect

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c186_incomplete_review_cannot_certify_first_notice
    (c : OfficeExpiryCase) time (incomplete : ¬ c.noticeReviewComplete) :
    ¬ OfficeLossEffectiveAtByCanon186 c time := by
  rintro ⟨act,event,first⟩
  exact incomplete first.2.1
#print axioms worker1_c186_incomplete_review_cannot_certify_first_notice

-- CIC:187:main@reconciled
open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c187_prospective_capable_holder_just_cause_permission
    (c : ResignationEligibilityCase)
    (capacity : c.responsibleForSelfAt c.person c.instant)
    (cause : c.justCauseFor c.act c.tenure c.person c.office c.instant) :
    PermittedByCanon187 c := capable_holder_with_just_cause_may_resign c capacity cause
#print axioms worker1_c187_prospective_capable_holder_just_cause_permission

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c187_other_tenure_cause_insufficient
    (c : ResignationEligibilityCase) other
    (_different : other ≠ c.tenure)
    (_causeOther : c.justCauseFor c.act other c.person c.office c.instant)
    (noCause : ¬ c.justCauseFor c.act c.tenure c.person c.office c.instant) :
    ¬ PermittedByCanon187 c := fun permitted => noCause permitted.2
#print axioms worker1_c187_other_tenure_cause_insufficient

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c187_no_sui_compos_capacity_blocks_this_permission
    (c : ResignationEligibilityCase) (incapable : ¬ c.responsibleForSelfAt c.person c.instant) :
    ¬ PermittedByCanon187 c := fun permitted => incapable permitted.1
#print axioms worker1_c187_no_sui_compos_capacity_blocks_this_permission

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c187_permission_does_not_exclude_actual_separate_fraud_invalidity
    (c : ResignationCase) (capacity : c.responsibleForSelfAt c.person c.instant)
    (cause : c.justCauseFor c.act c.tenure c.person c.office c.instant) (fraud : DeceitCausesResignation c) :
    PermittedByCanon187 c.toResignationEligibilityCase ∧ InvalidByCanon188 c :=
  canon187_permission_does_not_cancel_canon188 c capacity cause fraud
#print axioms worker1_c187_permission_does_not_exclude_actual_separate_fraud_invalidity

-- CIC:188:main@reconciled
open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c188_same_grave_unjust_causal_fear_invalidates
    (c : ResignationCase) event time (occurred : c.facts.facts.eventOccurred event time)
    (prior : time.tick ≤ c.instant.tick)
    (grave : c.graveFearInflicted event c.person) (unjust : c.fearUnjustlyInflicted event c.person)
    (cause : c.fearCausesResignation event c.person c.act c.tenure c.office) :
    InvalidByCanon188 c :=
  canon188_fear_requires_gravity_and_injustice c event time occurred prior grave unjust cause
#print axioms worker1_c188_same_grave_unjust_causal_fear_invalidates

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c188_unrelated_fear_cannot_establish_causal_route
    (c : ResignationCase)
    (noCause : ∀ event, ¬ c.fearCausesResignation event c.person c.act c.tenure c.office) :
    ¬ GraveUnjustFearCausesResignation c := by
  rintro ⟨event,time,_,_,_,_,caused⟩
  exact noCause event caused
#print axioms worker1_c188_unrelated_fear_cannot_establish_causal_route

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c188_same_event_deceit_causing_actual_resignation_invalid
    (c : ResignationCase) event time (occurred : c.facts.facts.eventOccurred event time)
    (prior : time.tick ≤ c.instant.tick)
    (deceit : c.deceit event c.person)
    (cause : c.deceitCausesResignation event c.person c.act c.tenure c.office) :
    InvalidByCanon188 c := .fraud ⟨event,time,occurred,prior,deceit,cause⟩
#print axioms worker1_c188_same_event_deceit_causing_actual_resignation_invalid

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c188_substantial_error_and_simony_independently_invalidate
    (c : ResignationCase) :
    (SubstantialErrorCausesResignation c → InvalidByCanon188 c) ∧
    (SimoniacResignation c → InvalidByCanon188 c) :=
  ⟨InvalidByCanon188.substantialError,InvalidByCanon188.simony⟩
#print axioms worker1_c188_substantial_error_and_simony_independently_invalidate

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c188_grave_fear_without_unjustice_no_ground_if_others_absent
    (c : ResignationCase)
    (notUnjust : ∀ event, ¬ c.fearUnjustlyInflicted event c.person)
    (noDeceit : ¬ DeceitCausesResignation c) (noError : ¬ SubstantialErrorCausesResignation c)
    (noSimony : ¬ SimoniacResignation c) : ¬ InvalidByCanon188 c :=
  grave_fear_alone_does_not_trigger_canon188 c notUnjust noDeceit noError noSimony
#print axioms worker1_c188_grave_fear_without_unjustice_no_ground_if_others_absent

-- CIC:189:p1@reconciled
open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p1_proper_written_resignation_form_without_oral_witnesses
    (c : OfficeResignationProcedure) (proper : ResignationMadeToProperAuthorityByCanon189p1 c)
    (form : c.form = .writing) (written : c.written c.resignationAct)
    (_noWitnesses : ¬ OralResignationWithTwoWitnessesByCanon189p1 c) :
    FormValidByCanon189p1 c := by
  refine ⟨proper,?_⟩
  rw [form]
  exact written
#print axioms worker1_c189p1_proper_written_resignation_form_without_oral_witnesses

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p1_actual_oral_before_two_distinct_witnesses
    (c : OfficeResignationProcedure) first second
    (proper : ResignationMadeToProperAuthorityByCanon189p1 c)
    (oral : c.form = .oral) (distinct : first ≠ second)
    (firstHeard : c.witnessedActualOralResignation first c.actualResignation.actualEvent c.resignationAct c.resignedAt)
    (secondHeard : c.witnessedActualOralResignation second c.actualResignation.actualEvent c.resignationAct c.resignedAt) :
    FormValidByCanon189p1 c := by
  refine ⟨proper,?_⟩
  rw [oral]
  exact ⟨first,second,distinct,firstHeard,secondHeard⟩
#print axioms worker1_c189p1_actual_oral_before_two_distinct_witnesses

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p1_single_actual_witness_not_enough
    (c : OfficeResignationProcedure) witness
    (oral : c.form = .oral)
    (atMostOne : ∀ other, c.witnessedActualOralResignation other c.actualResignation.actualEvent c.resignationAct c.resignedAt → other = witness) :
    ¬ FormValidByCanon189p1 c := oral_resignation_with_one_witness_lacks_valid_form c witness oral atMostOne
#print axioms worker1_c189p1_single_actual_witness_not_enough

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p1_written_to_incompetent_authority_no_valid_form
    (c : OfficeResignationProcedure) (_written : c.written c.resignationAct)
    (wrong : ¬ c.competentForProvision c.provisionAuthority c.office c.resignedAt) :
    ¬ FormValidByCanon189p1 c := writing_still_requires_correct_provision_authority c wrong
#print axioms worker1_c189p1_written_to_incompetent_authority_no_valid_form

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p1_merely_addressed_but_not_actually_made_to_authority_insufficient
    (c : OfficeResignationProcedure)
    (notMade : ¬ c.madeToAuthority c.resignationAct c.actualResignation.tenure c.holder c.office c.provisionAuthority c.resignedAt) :
    ¬ FormValidByCanon189p1 c := fun valid => notMade valid.1.2
#print axioms worker1_c189p1_merely_addressed_but_not_actually_made_to_authority_insufficient

-- CIC:189:p2@reconciled
open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p2_both_cause_conditions_clear_only_local_bar
    (c : OfficeResignationProcedure)
    (just : c.actualResignation.justCauseFor c.resignationAct c.actualResignation.tenure c.holder c.office c.resignedAt)
    (proportionate : c.proportionateCauseFor c.resignationAct c.actualResignation.tenure c.holder c.office c.resignedAt) :
    AcceptanceAllowedByCanon189p2 c := ⟨just,proportionate⟩
#print axioms worker1_c189p2_both_cause_conditions_clear_only_local_bar

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p2_prohibition_without_actual_acceptance
    (c : OfficeResignationProcedure) (review : c.causeReviewComplete)
    (notProportionate : ¬ c.proportionateCauseFor c.resignationAct c.actualResignation.tenure c.holder c.office c.resignedAt)
    (none : ∀ act time, ¬ ActualAcceptanceByCanon189p2 c act time) :
    AcceptanceForbiddenByCanon189p2 c ∧ AcceptanceDutyByCanon189p2 c :=
  ⟨⟨review,fun allowed => notProportionate allowed.2⟩,fun act time actual => False.elim (none act time actual)⟩
#print axioms worker1_c189p2_prohibition_without_actual_acceptance

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p2_actual_acceptance_without_proportionate_cause_violates
    (c : OfficeResignationProcedure) act time (actual : ActualAcceptanceByCanon189p2 c act time)
    (notProportionate : ¬ c.proportionateCauseFor c.resignationAct c.actualResignation.tenure c.holder c.office c.resignedAt) :
    ¬ AcceptanceDutyByCanon189p2 c :=
  acceptance_without_proportionate_cause_violates_canon189 c act time actual notProportionate
#print axioms worker1_c189p2_actual_acceptance_without_proportionate_cause_violates

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p2_wrong_tenure_acceptance_not_actual_acceptance_here
    (c : OfficeResignationProcedure) act time
    (wrong : ¬ c.acceptsResignation act c.resignationAct c.actualResignation.tenure c.provisionAuthority c.holder c.office) :
    ¬ ActualAcceptanceByCanon189p2 c act time := fun actual => wrong actual.2.2.2.1
#print axioms worker1_c189p2_wrong_tenure_acceptance_not_actual_acceptance_here

-- CIC:189:p3@reconciled
open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p3_acceptance_on_final_calendar_day_is_timely
    (c : OfficeResignationProcedure) act time
    (actual : ActualAcceptanceByCanon189p2 c act time) (verified : c.calendarVerified)
    (last : c.dateAt time = ThreeMonthAcceptanceDeadlineByCanon189p3 c) :
    TimelyAcceptanceActByCanon189p3 c act time :=
  ⟨actual,verified,by rw [last]; exact Nat.le_refl _⟩
#print axioms worker1_c189p3_acceptance_on_final_calendar_day_is_timely

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p3_late_after_final_calendar_day_fails
    (c : OfficeResignationProcedure) act time
    (late : c.calendar.ordinalDay (ThreeMonthAcceptanceDeadlineByCanon189p3 c) < c.calendar.ordinalDay (c.dateAt time)) :
    ¬ TimelyAcceptanceActByCanon189p3 c act time :=
  fun timely => (Nat.not_lt_of_ge timely.2.2) late
#print axioms worker1_c189p3_late_after_final_calendar_day_fails

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p3_elapsed_reviewed_no_acceptance_lacks_force
    (c : OfficeResignationProcedure) (required : ResignationRequiresAcceptanceByCanon189p3 c)
    (verified : c.calendarVerified)
    (elapsed : c.calendar.ordinalDay (ThreeMonthAcceptanceDeadlineByCanon189p3 c) <
      c.calendar.ordinalDay (c.dateAt c.assessmentAt))
    (review : c.acceptanceReviewComplete) (none : ¬ TimelyAcceptanceByCanon189p3 c) :
    ResignationWithoutForceByCanon189p3 c :=
  ⟨required,verified,elapsed,review,none⟩
#print axioms worker1_c189p3_elapsed_reviewed_no_acceptance_lacks_force

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p3_period_not_ended_cannot_lack_force_by_expiry
    (c : OfficeResignationProcedure)
    (notYet : c.calendar.ordinalDay (c.dateAt c.assessmentAt) ≤ c.calendar.ordinalDay (ThreeMonthAcceptanceDeadlineByCanon189p3 c)) :
    ¬ ResignationWithoutForceByCanon189p3 c := fun lapsed => (Nat.not_lt_of_ge notYet) lapsed.2.2.1
#print axioms worker1_c189p3_period_not_ended_cannot_lack_force_by_expiry

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p3_established_immediate_effect_reading
    (c : OfficeResignationProcedure) act time
    (operative : LegallyOperativeResignationByCanon189p3 c time)
    (required : ResignationRequiresAcceptanceByCanon189p3 c)
    (timely : TimelyAcceptanceActByCanon189p3 c act time)
    (reading : c.acceptanceEffectReading act = .onAcceptance)
    (established : c.acceptanceEffectRuleEstablished act c.actualResignation.tenure c.office .onAcceptance) :
    EffectByCanon189p3 c time :=
  .accepted act time time operative required timely (.onAcceptance reading established)
#print axioms worker1_c189p3_established_immediate_effect_reading

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p3_established_notification_effect_reading
    (c : OfficeResignationProcedure) act acceptedAt notifiedAt
    (operative : LegallyOperativeResignationByCanon189p3 c notifiedAt)
    (required : ResignationRequiresAcceptanceByCanon189p3 c)
    (timely : TimelyAcceptanceActByCanon189p3 c act acceptedAt)
    (reading : c.acceptanceEffectReading act = .onNotification)
    (established : c.acceptanceEffectRuleEstablished act c.actualResignation.tenure c.office .onNotification)
    (notice : FirstAcceptanceNotificationByCanon189p3 c act acceptedAt notifiedAt) :
    EffectByCanon189p3 c notifiedAt :=
  .accepted act acceptedAt notifiedAt operative required timely (.onNotification notifiedAt reading established notice)
#print axioms worker1_c189p3_established_notification_effect_reading

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p3_timely_acceptance_and_authorized_deferred_effect
    (c : OfficeResignationProcedure) act acceptedAt effectiveAt
    (operative : LegallyOperativeResignationByCanon189p3 c effectiveAt)
    (required : ResignationRequiresAcceptanceByCanon189p3 c)
    (timely : TimelyAcceptanceActByCanon189p3 c act acceptedAt)
    (reading : c.acceptanceEffectReading act = .deferred)
    (established : c.acceptanceEffectRuleEstablished act c.actualResignation.tenure c.office .deferred)
    (deferred : c.lawfulDeferredEffectOf act c.actualResignation.tenure c.office effectiveAt)
    (after : acceptedAt.tick ≤ effectiveAt.tick) (byAssessment : effectiveAt.tick ≤ c.assessmentAt.tick) :
    EffectByCanon189p3 c effectiveAt :=
  .accepted act acceptedAt effectiveAt operative required timely (.deferred effectiveAt reading established deferred after byAssessment)
#print axioms worker1_c189p3_timely_acceptance_and_authorized_deferred_effect

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p3_no_required_acceptance_actual_first_holder_communication_effect
    (c : OfficeResignationProcedure) act time
    (operative : LegallyOperativeResignationByCanon189p3 c time)
    (review : c.acceptanceRequirementReviewComplete)
    (notRequired : ¬ ResignationRequiresAcceptanceByCanon189p3 c)
    (communicated : FirstCommunicationByResignantByCanon189p3 c act time) :
    EffectByCanon189p3 c time :=
  .communicated act time operative review notRequired communicated
#print axioms worker1_c189p3_no_required_acceptance_actual_first_holder_communication_effect

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p3_no_established_effect_reading_no_timing_conclusion
    (c : OfficeResignationProcedure) act acceptedAt time
    (none : ∀ reading, ¬ c.acceptanceEffectRuleEstablished act c.actualResignation.tenure c.office reading) :
    ¬ EffectDateOfAcceptanceByCanon189p3 c act acceptedAt time := by
  intro effect
  cases effect with
  | onAcceptance _ established => exact none .onAcceptance established
  | onNotification _ _ established _ => exact none .onNotification established
  | deferred _ _ established _ _ _ => exact none .deferred established
#print axioms worker1_c189p3_no_established_effect_reading_no_timing_conclusion

-- CIC:189:p4@reconciled
open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p4_prospective_revocation_before_effect_without_actual_act
    (c : OfficeResignationProcedure)
    (live : c.resignationLegallyLiveAt c.resignationAct c.actualResignation.tenure c.holder c.office c.assessmentAt)
    (review : c.effectReviewCompleteThrough c.assessmentAt)
    (notYet : ¬ ∃ t, EffectByCanon189p3 c t ∧ t.tick ≤ c.assessmentAt.tick)
    (none : ∀ act time, ¬ ActualLawfulRevocationByCanon189p4 c act time) :
    RevocableByCanon189p4 c ∧ ¬ ∃ act time, ActualLawfulRevocationByCanon189p4 c act time := by
  refine ⟨⟨c.assessedAfterResignation,Nat.le_refl _,live,review,notYet⟩,?_⟩
  rintro ⟨act,time,actual⟩
  exact none act time actual
#print axioms worker1_c189p4_prospective_revocation_before_effect_without_actual_act

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p4_actual_effect_at_same_instant_bars_revocation
    (c : OfficeResignationProcedure) time (effective : EffectByCanon189p3 c time) :
    RevocationForbiddenAtByCanon189p4 c time ∧ ¬ RevocableAtByCanon189p4 c time :=
  ⟨⟨time,effective,Nat.le_refl _⟩,revocation_after_effect_is_unavailable c time time effective (Nat.le_refl _)⟩
#print axioms worker1_c189p4_actual_effect_at_same_instant_bars_revocation

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p4_incomplete_effect_review_no_established_permission
    (c : OfficeResignationProcedure) time (incomplete : ¬ c.effectReviewCompleteThrough time) :
    ¬ RevocableAtByCanon189p4 c time := fun revocable => incomplete revocable.2.2.2.1
#print axioms worker1_c189p4_incomplete_effect_review_no_established_permission

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p4_actual_new_canonical_title_after_loss_reacquires
    (c : OfficeResignationProcedure) lossTime act event time
    (lost : EffectByCanon189p3 c lossTime)
    (linked : c.actualResignation.facts.actEvent act = some event)
    (occurred : c.facts.eventOccurred event time)
    (newTitle : act ≠ c.actualResignation.tenure) (differentAct : act ≠ c.resignationAct)
    (provided : c.newCanonicalProvision act c.actualResignation.tenure c.holder c.office time)
    (after : lossTime.tick ≤ time.tick) (assessed : time.tick ≤ c.assessmentAt.tick) :
    PriorResignationDoesNotBarOtherTitleByCanon189p4 c ∧ ReacquiredByOtherTitleByCanon189p4 c :=
  ⟨⟨lossTime,lost⟩,⟨lossTime,act,event,time,lost,linked,occurred,newTitle,differentAct,provided,after,assessed⟩⟩
#print axioms worker1_c189p4_actual_new_canonical_title_after_loss_reacquires

open CanonLaw.Stage4.OfficeResignationProcedure in
 theorem worker1_c189p4_prior_effect_without_new_title_does_not_reacquire
    (c : OfficeResignationProcedure) time (effect : EffectByCanon189p3 c time)
    (none : ∀ act time, ¬ c.newCanonicalProvision act c.actualResignation.tenure c.holder c.office time) :
    PriorResignationDoesNotBarOtherTitleByCanon189p4 c ∧ ¬ ReacquiredByOtherTitleByCanon189p4 c :=
  ⟨⟨time,effect⟩,no_other_title_no_canon189_reacquisition_route c none⟩
#print axioms worker1_c189p4_prior_effect_without_new_title_does_not_reacquire

-- CIC:190:p1@reconciled
open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c190p1_current_same_authority_both_rights_prospective_gate
    (c : TransferAuthorityCase)
    (prior : c.rightToProvideAt c.issuer c.priorOffice c.proposedAt)
    (new : c.rightToProvideAt c.issuer c.newOffice c.proposedAt) :
    MayTransferByCanon190p1 c := ⟨prior,new⟩
#print axioms worker1_c190p1_current_same_authority_both_rights_prospective_gate

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c190p1_old_office_only_not_enough
    (c : TransferAuthorityCase) (_prior : c.rightToProvideAt c.issuer c.priorOffice c.proposedAt)
    (missing : ¬ c.rightToProvideAt c.issuer c.newOffice c.proposedAt) :
    ¬ MayTransferByCanon190p1 c := fun rights => missing rights.2
#print axioms worker1_c190p1_old_office_only_not_enough

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c190p1_right_at_other_time_not_current_dual_right
    (c : TransferAuthorityCase) otherTime
    (_old : c.rightToProvideAt c.issuer c.newOffice otherTime)
    (nowMissing : ¬ c.rightToProvideAt c.issuer c.newOffice c.proposedAt) :
    ¬ MayTransferByCanon190p1 c := fun rights => nowMissing rights.2
#print axioms worker1_c190p1_right_at_other_time_not_current_dual_right

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c190p1_normal_transfer_prerequisite_uses_both_current_rights
    (c : TransferCase) (effective : Canon190Prerequisites c) :
    c.rightToProvideAt c.issuer c.priorOffice c.proposedAt ∧ c.rightToProvideAt c.issuer c.newOffice c.proposedAt :=
  both_office_provision_rights_are_necessary c effective
#print axioms worker1_c190p1_normal_transfer_prerequisite_uses_both_current_rights

-- CIC:190:p2@reconciled
open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c190p2_actual_unwilling_holder_has_right_before_exercise
    (c : TransferCase) (unwilling : TransferUnwillingByCanon190p2 c) :
    RightToPresentContraryArgumentsByCanon190p2 c := unwilling
#print axioms worker1_c190p2_actual_unwilling_holder_has_right_before_exercise

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c190p2_grave_cause_procedure_and_right_all_required
    (c : TransferCase) (effective : Canon190Prerequisites c) (unwilling : TransferUnwillingByCanon190p2 c) :
    GraveTransferCauseByCanon190p2 c ∧ PrescribedTransferProcedureObservedByCanon190p2 c ∧
      HolderObjectionRightPreservedByCanon190p2 c :=
  unwilling_transfer_needs_grave_cause_procedure_and_objections c effective unwilling
#print axioms worker1_c190p2_grave_cause_procedure_and_right_all_required

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c190p2_unknown_neither_willing_nor_unwilling_not_protected_route
    (c : TransferCase) (unknownWilling : ¬ TransferWillingByCanon190p2 c)
    (unknownUnwilling : ¬ TransferUnwillingByCanon190p2 c) :
    ¬ Canon190UnwillingHolderProtected c := by
  intro valid
  exact valid.elim unknownWilling (fun actual => unknownUnwilling actual.1)
#print axioms worker1_c190p2_unknown_neither_willing_nor_unwilling_not_protected_route

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c190p2_suppressed_objections_block_involuntary_prerequisite
    (c : TransferCase) (unwilling : TransferUnwillingByCanon190p2 c)
    (suppressed : ¬ HolderObjectionRightPreservedByCanon190p2 c) :
    ¬ Canon190Prerequisites c :=
  fun effective => suppressed (unwilling_transfer_needs_grave_cause_procedure_and_objections c effective unwilling).2.2
#print axioms worker1_c190p2_suppressed_objections_block_involuntary_prerequisite

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c190p2_actual_unobserved_applicable_procedure_blocks_compliance
    (c : TransferCase) law
    (applies : c.applicableProcedure law c.transfer.id c.priorOffice c.newOffice c.proposedAt)
    (missing : ¬ c.procedureObserved law c.transfer.id c.issuer c.proposedAt) :
    ¬ PrescribedTransferProcedureObservedByCanon190p2 c := fun complied => missing (complied.2 law applies)
#print axioms worker1_c190p2_actual_unobserved_applicable_procedure_blocks_compliance

-- CIC:190:p3@reconciled
open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c190p3_actual_written_recognized_notice_establishes_prerequisite
    (c : OfficeActionNoticeCase) notice
    (kind : c.kind = .transfer) (recognized : c.recognizedNotice notice)
    (written : notice.isWritten notice.writtenNotice.id) :
    Canon190p3TransferPrerequisite c := by
  have same := c.noticeCoherent notice recognized
  exact ⟨kind,notice,recognized,written,same.2.2.2.2.2.2⟩
#print axioms worker1_c190p3_actual_written_recognized_notice_establishes_prerequisite

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c190p3_actual_notice_prerequisite_keeps_tenure_and_office
    (c : OfficeActionNoticeCase) (prerequisite : Canon190p3TransferPrerequisite c) :
    ∃ notice : OfficeCommunication, notice.action.id = c.action ∧ notice.kind = c.kind ∧ notice.holder = c.holder ∧
      notice.office = c.office ∧ notice.tenure = c.tenure ∧ notice.isWritten notice.writtenNotice.id :=
  written_effect_prerequisite_is_for_same_action_and_holder c prerequisite.2
#print axioms worker1_c190p3_actual_notice_prerequisite_keeps_tenure_and_office

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c190p3_no_recognized_notice_no_prerequisite
    (c : OfficeActionNoticeCase) (none : ∀ notice, ¬ c.recognizedNotice notice) :
    ¬ Canon190p3TransferPrerequisite c :=
  (no_notice_prevents_canon190_and_canon193_effect_prerequisites c none).1
#print axioms worker1_c190p3_no_recognized_notice_no_prerequisite

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c190p3_actual_oral_intimations_do_not_suffice
    (c : OfficeActionNoticeCase) (oral : ∀ notice, c.recognizedNotice notice → ¬ notice.isWritten notice.writtenNotice.id) :
    ¬ Canon190p3TransferPrerequisite c := by
  rintro ⟨_,notice,actual,written,_⟩
  exact oral notice actual written
#print axioms worker1_c190p3_actual_oral_intimations_do_not_suffice

open CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c190p3_later_written_notice_cannot_satisfy_at_earlier_query
    (c : OfficeActionNoticeCase) time
    (later : ∀ notice, c.recognizedNotice notice → time.tick < notice.noticeEvent.occurredAt.tick) :
    ¬ WrittenEffectPrerequisiteAt c time := by
  rintro ⟨notice,actual,_,byQuery⟩
  exact (Nat.not_le_of_gt (later notice actual)) byQuery
#print axioms worker1_c190p3_later_written_notice_cannot_satisfy_at_earlier_query

-- CIC:191:p1@reconciled
open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p1_first_actual_canonical_possession_default_vacancy
    (c : TransferPossessionCase) event time
    (possession : FirstCanonicalPossessionByCanon191 c event time)
    (review : c.exceptionReviewComplete time)
    (noLaw : ¬ ApplicableContraryVacancyLawByCanon191p1 c time)
    (noDirection : ¬ ∃ act, ActualContraryAuthorityDirectionByCanon191p1 c act time) :
    PriorOfficeVacatedAtByCanon191 c time :=
  canonical_possession_vacates_prior_office_by_default c time ⟨⟨event,possession⟩,review,noLaw,noDirection⟩
#print axioms worker1_c191p1_first_actual_canonical_possession_default_vacancy

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p1_effective_transfer_without_possession_no_default_vacancy
    (c : TransferPossessionCase) time
    (noPossession : ∀ event, ¬ ActualCanonicalPossessionByCanon191 c event time) :
    ¬ DefaultPriorOfficeVacancyByCanon191p1 c time := by
  rintro ⟨⟨event,first⟩,_,_,_⟩
  exact noPossession event first.1
#print axioms worker1_c191p1_effective_transfer_without_possession_no_default_vacancy

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p1_lawful_alternate_vacancy_time_conditional
    (c : TransferPossessionCase) law time
    (review : c.exceptionReviewComplete time)
    (applies : c.applicableContraryLaw law c.transfer.transfer.id c.transfer.priorTenure c.transfer.priorOffice c.transfer.newOffice time)
    (prescribed : c.lawPrescribesVacancyAt law c.transfer.transfer.id c.transfer.priorTenure c.transfer.priorOffice c.transfer.newOffice time)
    (after : c.effectiveEvent.occurredAt.tick ≤ time.tick) (assessed : time.tick ≤ c.assessmentAt.tick) :
    PriorOfficeVacatedAtByCanon191 c time ∧ ¬ DefaultPriorOfficeVacancyByCanon191p1 c time :=
  ⟨.byContraryLaw law time review applies prescribed after assessed,fun default => default.2.2.1 ⟨law,applies⟩⟩
#print axioms worker1_c191p1_lawful_alternate_vacancy_time_conditional

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p1_actual_competent_direction_blocks_default
    (c : TransferPossessionCase) act time
    (direction : ActualContraryAuthorityDirectionByCanon191p1 c act time) :
    ¬ DefaultPriorOfficeVacancyByCanon191p1 c time :=
  contrary_authority_direction_blocks_default_vacancy c act time direction
#print axioms worker1_c191p1_actual_competent_direction_blocks_default

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p1_possession_in_different_new_title_does_not_count
    (c : TransferPossessionCase) event time
    (wrong : ¬ c.canonicallyPossessesOffice event c.transfer.transfer.id c.newTenure c.transfer.holder c.transfer.newOffice) :
    ¬ ActualCanonicalPossessionByCanon191 c event time := fun actual => wrong actual.2.1
#print axioms worker1_c191p1_possession_in_different_new_title_does_not_count

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p1_incomplete_source_review_blocks_default
    (c : TransferPossessionCase) time (unknown : ¬ c.exceptionReviewComplete time) :
    ¬ DefaultPriorOfficeVacancyByCanon191p1 c time := fun default => unknown default.2.1
#print axioms worker1_c191p1_incomplete_source_review_blocks_default

-- CIC:191:p2@reconciled
open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p2_effective_transfer_before_any_canonical_possession_due_not_paid
    (c : TransferPossessionCase) time remuneration
    (assigned : c.remunerationAssignedToPriorAt remuneration c.transfer.priorTenure c.transfer.holder c.transfer.priorOffice time)
    (after : c.effectiveEvent.occurredAt.tick ≤ time.tick) (assessed : time.tick ≤ c.assessmentAt.tick)
    (review : c.possessionReviewComplete)
    (none : ¬ ∃ event when, ActualCanonicalPossessionByCanon191 c event when ∧ when.tick ≤ time.tick)
    (unpaid : ¬ ActualRemunerationPaymentByCanon191p2 c time remuneration) :
    PriorOfficeRemunerationDueByCanon191 c time remuneration ∧
      ¬ ActualRemunerationPaymentByCanon191p2 c time remuneration :=
  ⟨prior_salary_is_due_between_transfer_and_possession c time remuneration assigned after assessed review none,unpaid⟩
#print axioms worker1_c191p2_effective_transfer_before_any_canonical_possession_due_not_paid

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p2_alternate_earlier_vacancy_does_not_remove_remuneration
    (c : TransferPossessionCase) vacancy time remuneration
    (_alternate : PriorOfficeVacatedAtByCanon191 c vacancy) (_earlier : vacancy.tick ≤ time.tick)
    (assigned : c.remunerationAssignedToPriorAt remuneration c.transfer.priorTenure c.transfer.holder c.transfer.priorOffice time)
    (after : c.effectiveEvent.occurredAt.tick ≤ time.tick) (assessed : time.tick ≤ c.assessmentAt.tick)
    (review : c.possessionReviewComplete)
    (none : ¬ ∃ event when, ActualCanonicalPossessionByCanon191 c event when ∧ when.tick ≤ time.tick) :
    PriorOfficeRemunerationDueByCanon191 c time remuneration :=
  prior_salary_is_due_between_transfer_and_possession c time remuneration assigned after assessed review none
#print axioms worker1_c191p2_alternate_earlier_vacancy_does_not_remove_remuneration

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p2_exact_canonical_possession_ends_prior_remuneration
    (c : TransferPossessionCase) event time remuneration
    (actual : ActualCanonicalPossessionByCanon191 c event time) :
    ¬ PriorOfficeRemunerationDueByCanon191 c time remuneration :=
  prior_salary_route_ends_at_possession c event time remuneration actual
#print axioms worker1_c191p2_exact_canonical_possession_ends_prior_remuneration

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p2_unknown_possession_review_not_affirmative_entitlement
    (c : TransferPossessionCase) time remuneration (unknown : ¬ c.possessionReviewComplete) :
    ¬ PriorOfficeRemunerationDueByCanon191 c time remuneration :=
  fun due => unknown due.2.2.2.1
#print axioms worker1_c191p2_unknown_possession_review_not_affirmative_entitlement

open CanonLaw.Stage4.OfficeTransfer in
 theorem worker1_c191p2_other_title_remuneration_not_due_under_this_route
    (c : TransferPossessionCase) time remuneration
    (wrong : ¬ c.remunerationAssignedToPriorAt remuneration c.transfer.priorTenure c.transfer.holder c.transfer.priorOffice time) :
    ¬ PriorOfficeRemunerationDueByCanon191 c time remuneration :=
  fun due => wrong due.1
#print axioms worker1_c191p2_other_title_remuneration_not_due_under_this_route

-- CIC:192:main@reconciled
open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c192_actual_competent_legitimate_decree_route_independent_of_automatic
    (d : DecreeRemovalCase)
    (competent : d.competentForRemoval d.issuer d.officeTenure d.office d.event.occurredAt)
    (legitimate : d.legitimatelyIssued d.act.id) :
    RemovalByCanon192 d.toRemovalSubjectCase :=
  competent_legitimate_decree_removes_by_canon192 d competent legitimate
#print axioms worker1_c192_actual_competent_legitimate_decree_route_independent_of_automatic

open CanonLaw.Stage4.OfficeRemoval CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c192_actual_law_route_exact_same_subject_without_decree
    (subject : RemovalSubjectCase) (automatic : RemovalCase)
    (person : automatic.person = subject.person) (office : automatic.office = subject.office)
    (facts : automatic.facts = subject.facts) (time : automatic.assessmentTime = subject.assessmentAt)
    (removed : RemovedByCanon194 automatic)
    (sameTenure : automatic.tenure = subject.officeTenure) :
    RemovalByCanon192 subject :=
  canon194_removal_supplies_canon192_law_route subject automatic person office facts time removed sameTenure
#print axioms worker1_c192_actual_law_route_exact_same_subject_without_decree

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c192_no_decree_authority_or_same_tenure_law_route
    (subject : RemovalSubjectCase)
    (incompetent : ∀ d : DecreeRemovalCase, d.toRemovalSubjectCase = subject →
      ¬ d.competentForRemoval d.issuer d.officeTenure d.office d.event.occurredAt)
    (noLaw : ∀ automatic : RemovalCase, automatic.person = subject.person →
      automatic.office = subject.office → automatic.facts = subject.facts →
      automatic.assessmentTime = subject.assessmentAt → automatic.tenure = subject.officeTenure →
      ¬ RemovedByCanon194 automatic) :
    ¬ RemovalByCanon192 subject :=
  unsupported_decree_and_absent_canon194_ground_do_not_remove subject incompetent noLaw
#print axioms worker1_c192_no_decree_authority_or_same_tenure_law_route

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c192_contract_right_retained_despite_unperformed_preservation
    (d : DecreeRemovalCase) contract right
    (competent : d.competentForRemoval d.issuer d.officeTenure d.office d.event.occurredAt)
    (legitimate : d.legitimatelyIssued d.act.id)
    (acquired : d.acquiredContractRight contract d.officeTenure d.person d.office right)
    (unpreserved : ¬ d.preservesContractRight d.act.id contract d.officeTenure d.person d.office right) :
    RemovalByCanon192 d.toRemovalSubjectCase ∧ ContractRightRetainedUnderCanon192 d contract right ∧
      ¬ ContractRightsPreservedByCanon192 d := by
  have result := decree_removal_does_not_erase_contract_right d contract competent legitimate right acquired
  exact ⟨result.1,result.2,fun fulfilled => unpreserved (fulfilled contract right result.2)⟩
#print axioms worker1_c192_contract_right_retained_despite_unperformed_preservation

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c192_unrelated_contract_right_does_not_establish_retained_claim
    (d : DecreeRemovalCase) contract right
    (notAcquired : ¬ d.acquiredContractRight contract d.officeTenure d.person d.office right) :
    ¬ ContractRightRetainedUnderCanon192 d contract right :=
  fun retained => notAcquired retained.2.2
#print axioms worker1_c192_unrelated_contract_right_does_not_establish_retained_claim

-- CIC:193:p1@reconciled
open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p1_actual_indefinite_title_grave_cause_and_procedure
    (c : TenureRemovalCase) (indefinite : c.tenure = .indefinite)
    (grave : GraveCauseByCanon193p1 c)
    (procedure : PrescribedRemovalProcedureObservedByCanon193p1 c) :
    Canon193RemovalPrerequisite c := .indefinite indefinite grave procedure
#print axioms worker1_c193p1_actual_indefinite_title_grave_cause_and_procedure

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p1_indefinite_title_no_grave_cause_blocks_prerequisite
    (c : TenureRemovalCase) (indefinite : c.tenure = .indefinite)
    (none : ¬ GraveCauseByCanon193p1 c) :
    ¬ Canon193RemovalPrerequisite c :=
  fun prerequisite => none (indefinite_tenure_requires_grave_cause_and_procedure c indefinite prerequisite).1
#print axioms worker1_c193p1_indefinite_title_no_grave_cause_blocks_prerequisite

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p1_omitted_same_removal_procedure_blocks_indefinite_route
    (c : TenureRemovalCase) (indefinite : c.tenure = .indefinite) law
    (applies : c.applicableRemovalProcedure law c.decree.act.id c.decree.officeTenure c.decree.office c.decree.event.occurredAt)
    (missing : ¬ c.procedureObservedBy law c.decree.act.id c.decree.issuer c.decree.event.occurredAt) :
    ¬ Canon193RemovalPrerequisite c :=
  fun prerequisite => missing ((indefinite_tenure_requires_grave_cause_and_procedure c indefinite prerequisite).2.2 law applies)
#print axioms worker1_c193p1_omitted_same_removal_procedure_blocks_indefinite_route

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p1_incomplete_procedural_scope_no_indefinite_permission
    (c : TenureRemovalCase) (indefinite : c.tenure = .indefinite)
    (unknown : ¬ c.procedureSurveyComplete) :
    ¬ Canon193RemovalPrerequisite c :=
  fun prerequisite => unknown (indefinite_tenure_requires_grave_cause_and_procedure c indefinite prerequisite).2.1
#print axioms worker1_c193p1_incomplete_procedural_scope_no_indefinite_permission

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p1_cause_for_other_office_not_same_removal
    (c : TenureRemovalCase) other
    (_other : c.graveCauseForRemoval c.decree.act.id c.decree.officeTenure c.decree.person other c.decree.event.occurredAt)
    (missing : ¬ c.graveCauseForRemoval c.decree.act.id c.decree.officeTenure c.decree.person c.decree.office c.decree.event.occurredAt) :
    ¬ GraveCauseByCanon193p1 c := missing
#print axioms worker1_c193p1_cause_for_other_office_not_same_removal
