import CanonLaw.Core.Coherence
import CanonLaw.Sources.Identity

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.166 §3 and 168–170. These are local election conditions and invalidity
routes, not a full canonical election procedure. -/
namespace CanonLaw.Stage4.ElectionBasics

open CanonLaw.Ontology

structure ElectionCase where
  facts : CoherentFacts
  /-- The identified event is the opening of this election. -/
  event : Event
  occurrence : eventCoherent facts event
  college : InstitutionId
  member : PhysicalPersonId → InstitutionId → Prop
  memberAt : PhysicalPersonId → InstitutionId → Instant → Prop
  membershipAtOpening : ∀ p, member p college ↔ memberAt p college event.occurredAt
  admitsPrincipal : EventId → PhysicalPersonId → InstitutionId → EventId → Prop
  titleConfersVote : PhysicalPersonId → String → Prop
  /-- Ballots are indexed by the person in whose name the vote is cast,
  independent of the physical actor of a legitimate proxy vote. -/
  ballotActsBy : PhysicalPersonId → List ActId
  ballotPrincipal : ActId → PhysicalPersonId → Prop
  principalUnique : ∀ act p q, ballotPrincipal act p → ballotPrincipal act q → p = q
  ballotRound : ActId → Nat
  ballotScrutiny : ActId → EventId
  roundOfScrutiny : EventId → Nat
  scrutinyOfElection : EventId → EventId → Prop
  ballotsByDistinct : ∀ p, (ballotActsBy p).Nodup
  ballotOfElection : ActId → EventId → Prop
  ballotActorFor : ActId → SubjectId → PhysicalPersonId → Prop
  ballotActors : ∀ p ballot, ballot ∈ ballotActsBy p →
    ∃ actor, facts.facts.participant ballot actor .actor ∧ ballotActorFor ballot actor p
  ballotsLinked : ∀ p ballot, ballot ∈ ballotActsBy p →
    ballotOfElection ballot event.id ∧ ballotPrincipal ballot p ∧
    scrutinyOfElection (ballotScrutiny ballot) event.id ∧ ballotRound ballot = roundOfScrutiny (ballotScrutiny ballot) ∧
    (∃ occurredAt, facts.facts.eventOccurred (ballotScrutiny ballot) occurredAt) ∧
    ∃ castEvent castTime, facts.actEvent ballot = some castEvent ∧ facts.facts.eventOccurred castEvent castTime
  ballotsComplete : ∀ p ballot castEvent castTime, ballotOfElection ballot event.id →
    ballotPrincipal ballot p → facts.actEvent ballot = some castEvent → facts.facts.eventOccurred castEvent castTime →
    ballot ∈ ballotActsBy p
  freedomActuallyImpeded : EventId → Prop
  electorRoster : List PhysicalPersonId
  rosterDistinct : electorRoster.Nodup
  rosterComplete : ∀ p, member p college ↔ p ∈ electorRoster
  electors : Nat
  electorsMatchRoster : electors = electorRoster.length
  overlookedRoster : List PhysicalPersonId
  omittedFromConvocation : EventId → PhysicalPersonId → Prop
  overlookedExactly : ∀ p, p ∈ overlookedRoster ↔ member p college ∧ omittedFromConvocation event.id p
  overlookedDistinct : overlookedRoster.Nodup
  overlookedIncluded : ∀ p ∈ overlookedRoster, p ∈ electorRoster
  overlooked : Nat
  overlookedMatchRoster : overlooked = overlookedRoster.length
  actuallyPresent : PhysicalPersonId → Prop
  overlookedPresentRoster : List PhysicalPersonId
  presentDistinct : overlookedPresentRoster.Nodup
  presentExactly : ∀ p,
    p ∈ overlookedPresentRoster ↔ p ∈ overlookedRoster ∧ actuallyPresent p
  overlookedActuallyPresent : Nat
  presentMatchRoster : overlookedActuallyPresent = overlookedPresentRoster.length
  overlookedBound : overlooked ≤ electors
  presentBound : overlookedActuallyPresent ≤ overlooked

/-- One vote per person *in each ballot round*. The same elector may vote
again after an indecisive round under c.119 n.1. -/
def Canon168OneVote (c : ElectionCase) : Prop :=
  ∀ p first second,
    first ∈ c.ballotActsBy p → second ∈ c.ballotActsBy p →
      c.ballotRound first = c.ballotRound second → first = second

theorem actual_ballot_cannot_be_omitted_from_own_name_roster
    (c : ElectionCase) (p : PhysicalPersonId) (act : ActId) (event : EventId) (time : Instant)
    (sameElection : c.ballotOfElection act c.event.id) (principal : c.ballotPrincipal act p)
    (linked : c.facts.actEvent act = some event) (actual : c.facts.facts.eventOccurred event time) :
    act ∈ c.ballotActsBy p := c.ballotsComplete p act event time sameElection principal linked actual

theorem distinct_own_name_ballots_in_one_scrutiny_violate_canon168
    (c : ElectionCase) (p : PhysicalPersonId) (first second : ActId)
    (firstCast : first ∈ c.ballotActsBy p) (secondCast : second ∈ c.ballotActsBy p)
    (distinct : first ≠ second) (sameScrutiny : c.ballotScrutiny first = c.ballotScrutiny second) :
    ¬ Canon168OneVote c := by
  intro compliant
  have firstRound := (c.ballotsLinked p first firstCast).2.2.2.1
  have secondRound := (c.ballotsLinked p second secondCast).2.2.2.1
  apply distinct
  apply compliant p first second firstCast secondCast
  rw [firstRound,secondRound,sameScrutiny]

theorem two_ballots_violate_canon168 (c : ElectionCase)
    (p : PhysicalPersonId) (first second : ActId)
    (two : c.ballotActsBy p = [first, second])
    (sameRound : c.ballotRound first = c.ballotRound second) :
    ¬ Canon168OneVote c := by
  intro compliant
  have distinct := c.ballotsByDistinct p
  rw [two] at distinct
  have different : first ≠ second := by
    intro equal
    exact (List.nodup_cons.mp distinct).1
      (List.mem_singleton.mpr equal)
  apply different
  apply compliant p first second
  · rw [two]
    exact List.mem_cons_self
  · rw [two]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · exact sameRound

theorem two_votes_in_distinct_rounds_respect_local_one_vote_rule
    (first second : ActId)
    (round : ActId → Nat)
    (firstRound : round first = 1)
    (secondRound : round second = 2) :
    ∀ a b, a ∈ [first, second] → b ∈ [first, second] →
      round a = round b → a = b := by
  intro a b aCast bCast same
  simp only [List.mem_cons, List.not_mem_nil, or_false] at aCast bCast
  rcases aCast with ha | ha <;> rcases bCast with hb | hb
  · exact ha.trans hb.symm
  · subst a
    subst b
    rw [firstRound, secondRound] at same
    cases same
  · subst a
    subst b
    rw [secondRound, firstRound] at same
    cases same
  · exact ha.trans hb.symm

theorem several_titles_do_not_change_one_vote_limit (c : ElectionCase)
    (p : PhysicalPersonId) (a b : String)
    (_firstTitle : c.titleConfersVote p a)
    (_secondTitle : c.titleConfersVote p b)
    (compliant : Canon168OneVote c)
    (first second : ActId)
    (firstCast : first ∈ c.ballotActsBy p)
    (secondCast : second ∈ c.ballotActsBy p)
    (sameRound : c.ballotRound first = c.ballotRound second) :
    first = second :=
  compliant p first second firstCast secondCast sameRound

/-- Admission is an actual admission of an elector's own vote, even if the
admitted person never casts it. The actor of a purported proxy act is not by
that fact admitted as an elector in his or her own name. -/
def ActualAdmissionByCanon169 (c : ElectionCase) (p : PhysicalPersonId) (time : Instant) : Prop :=
  ∃ event, c.facts.facts.eventOccurred event time ∧ c.admitsPrincipal event p c.college c.event.id

/-- C.169 supplies an actual membership-based necessary validity condition
for the election, without asserting sufficiency. -/
def Canon169MemberAdmission (c : ElectionCase) : Prop :=
  ∀ p time, ActualAdmissionByCanon169 c p time → c.memberAt p c.college time

inductive InvalidByCanon169 (c : ElectionCase) : Prop where
  | outsiderAdmitted : (p : PhysicalPersonId) → (time : Instant) →
      ActualAdmissionByCanon169 c p time → ¬ c.memberAt p c.college time → InvalidByCanon169 c

theorem admitted_nonmember_violates_canon169 (c : ElectionCase)
    (p : PhysicalPersonId) (time : Instant) (admitted : ActualAdmissionByCanon169 c p time)
    (outsider : ¬ c.memberAt p c.college time) : ¬ Canon169MemberAdmission c :=
  fun condition => outsider (condition p time admitted)

theorem admitted_nonmember_invalidates_under_canon169 (c : ElectionCase)
    (p : PhysicalPersonId) (time : Instant) (admitted : ActualAdmissionByCanon169 c p time)
    (outsider : ¬ c.memberAt p c.college time) : InvalidByCanon169 c :=
  InvalidByCanon169.outsiderAdmitted p time admitted outsider

theorem member_only_admission_excludes_canon169_invalidity
    (c : ElectionCase) (condition : Canon169MemberAdmission c) : ¬ InvalidByCanon169 c := by
  rintro ⟨p,time,admitted,outsider⟩
  exact outsider (condition p time admitted)

theorem only_members_admitted_meets_canon169 (c : ElectionCase)
    (allMembers : ∀ p time, ActualAdmissionByCanon169 c p time → c.memberAt p c.college time) :
    Canon169MemberAdmission c := allMembers

/-- C.170 requires an actual impediment, not just a complaint or report. -/
inductive InvalidByCanon170 (c : ElectionCase) : Prop where
  | impeded : c.freedomActuallyImpeded c.event.id → InvalidByCanon170 c

theorem actual_impediment_invalidates_election (c : ElectionCase)
    (impeded : c.freedomActuallyImpeded c.event.id) :
    InvalidByCanon170 c := InvalidByCanon170.impeded impeded

theorem no_actual_impediment_no_canon170_invalidity (c : ElectionCase)
    (free : ¬ c.freedomActuallyImpeded c.event.id) :
    ¬ InvalidByCanon170 c := by
  intro invalid
  cases invalid with
  | impeded impediment => exact free impediment

/-- C.172 assesses the identified ballot, not a generic voter trait. Grave
fear or fraud invalidates when it caused a directed choice, whether the
pressure was direct or indirect. -/
inductive CoercionMethod where | direct | indirect deriving DecidableEq, Repr
inductive CoercionCause where | graveFear | deceit deriving DecidableEq, Repr
inductive DirectedChoice where
  | one (person : PhysicalPersonId)
  | alternatives (persons : List PhysicalPersonId)

def DirectedChoice.includes : DirectedChoice → PhysicalPersonId → Prop
  | .one target, person => person = target
  | .alternatives targets, person => targets.Nodup ∧ 2 ≤ targets.length ∧ person ∈ targets

structure VoteCondition where
  attachment : ActId
  attachedAt : Instant
  content : String

structure VoteCase where
  election : ElectionCase
  ballot : ActId
  voter : PhysicalPersonId
  cast : ballot ∈ election.ballotActsBy voter
  castingActor : SubjectId
  actor : election.facts.facts.participant ballot castingActor .actor
  attributed : election.ballotActorFor ballot castingActor voter
  linked : election.ballotOfElection ballot election.event.id
  free : Prop
  choiceAttributed : ActId → PhysicalPersonId → Prop
  causedDirectedChoice : EventId → PhysicalPersonId → ActId → CoercionMethod → CoercionCause → DirectedChoice → Prop
  secret : Prop
  certain : Prop
  determined : Prop
  attachedConditions : List VoteCondition
  conditionsDistinct : attachedConditions.Nodup
  attachesConditionTo : VoteCondition → ActId → Prop
  conditionsExactly : ∀ condition, condition ∈ attachedConditions ↔
    attachesConditionTo condition ballot ∧ ∃ event,
      election.facts.actEvent condition.attachment = some event ∧
      election.facts.facts.eventOccurred event condition.attachedAt

def Canon172CoercedChoice (c : VoteCase) : Prop :=
  ∃ compulsion atTime castEvent castTime method cause target person,
    c.election.facts.facts.eventOccurred compulsion atTime ∧
    c.election.facts.actEvent c.ballot = some castEvent ∧ c.election.facts.facts.eventOccurred castEvent castTime ∧
    atTime.tick ≤ castTime.tick ∧ c.causedDirectedChoice compulsion c.voter c.ballot method cause target ∧
    target.includes person ∧ c.choiceAttributed c.ballot person

/-- Conditions attached before the election are dropped from the ballot's
effective condition list. This says nothing about conditions attached later. -/
def effectiveConditionsUnder172 (c : VoteCase) : List VoteCondition :=
  c.attachedConditions.filter
    (fun condition => c.election.event.occurredAt.tick ≤ condition.attachedAt.tick)

theorem preelection_condition_is_ignored (c : VoteCase)
    (condition : VoteCondition)
    (before : condition.attachedAt.tick < c.election.event.occurredAt.tick) :
    condition ∉ effectiveConditionsUnder172 c := by
  intro included
  have notBefore := (List.mem_filter.mp included).2
  exact (Nat.not_le_of_gt before) (of_decide_eq_true notBefore)

theorem actual_condition_at_or_after_election_not_ignored_by_canon172p2
    (c : VoteCase) (condition : VoteCondition) (attached : condition ∈ c.attachedConditions)
    (notBefore : c.election.event.occurredAt.tick ≤ condition.attachedAt.tick) :
    condition ∈ effectiveConditionsUnder172 c :=
  List.mem_filter.mpr ⟨attached, decide_eq_true notBefore⟩

/-- Absolutum is the absence of effective conditions, taking the expressly
ignored pre-election conditions in §2 into account. Actual source-relative
secrecy, certainty and determinacy remain separately classified. -/
def VoteCase.absolute (c : VoteCase) : Prop := effectiveConditionsUnder172 c = []

def Canon172ValidForm (c : VoteCase) : Prop :=
  c.free ∧ ¬ Canon172CoercedChoice c ∧ c.secret ∧ c.certain ∧
    c.absolute ∧ c.determined

inductive InvalidByCanon172 (c : VoteCase) : Prop where
  | unfree : ¬ c.free → InvalidByCanon172 c
  | coerced : Canon172CoercedChoice c → InvalidByCanon172 c
  | unsecret : ¬ c.secret → InvalidByCanon172 c
  | uncertain : ¬ c.certain → InvalidByCanon172 c
  | conditional : ¬ c.absolute → InvalidByCanon172 c
  | indeterminate : ¬ c.determined → InvalidByCanon172 c

theorem direct_or_indirect_coercion_invalidates_vote (c : VoteCase)
    (coerced : Canon172CoercedChoice c) : InvalidByCanon172 c := InvalidByCanon172.coerced coerced

theorem missing_vote_formality_invalidates (c : VoteCase)
    (unsecret : ¬ c.secret ∨ ¬ c.certain ∨
      ¬ c.absolute ∨ ¬ c.determined) : InvalidByCanon172 c := by
  rcases unsecret with h | h | h | h
  · exact InvalidByCanon172.unsecret h
  · exact InvalidByCanon172.uncertain h
  · exact InvalidByCanon172.conditional h
  · exact InvalidByCanon172.indeterminate h

theorem canon172_form_excludes_its_invalidity_routes (c : VoteCase)
    (valid : Canon172ValidForm c) : ¬ InvalidByCanon172 c := by
  intro invalid
  cases invalid with
  | unfree h => exact h valid.1
  | coerced h => exact valid.2.1 h
  | unsecret h => exact h valid.2.2.1
  | uncertain h => exact h valid.2.2.2.1
  | conditional h => exact h valid.2.2.2.2.1
  | indeterminate h => exact h valid.2.2.2.2.2

/-- C.171 §1 concerns capacity at the actual voting instant. The
sentence and decree routes are distinct. -/
inductive ExcommunicationInstrumentKind where
  | judicialSentence | imposingDecree | declaringDecree
  deriving DecidableEq

structure VoterEligibilityFacts where
  election : ElectionCase
  capableOfHumanAct : PhysicalPersonId → Instant → Prop
  activeVoice : PhysicalPersonId → InstitutionId → EventId → Instant → Prop
  excommunicationInstrument : ActId → PhysicalPersonId → ExcommunicationInstrumentKind → Instant → Prop
  operativeExcommunicationThrough : ActId → PhysicalPersonId → Instant → Prop
  defectedFromChurchCommunion : PhysicalPersonId → Instant → Prop
  defectionFromChurchCommunionNotorious : PhysicalPersonId → Instant → Prop

/-- This relation supplies the particular legal instrument and current
operative effect as classified legal evidence. It does not determine when
an excommunication is incurred, declared, suspended, or remitted. -/
def ExcommunicationThroughCanon171n3 (c : VoterEligibilityFacts) (p : PhysicalPersonId)
    (time : Instant) (kind : ExcommunicationInstrumentKind) : Prop :=
  ∃ act event imposedAt, c.election.facts.actEvent act = some event ∧
    c.election.facts.facts.eventOccurred event imposedAt ∧ imposedAt.tick ≤ time.tick ∧
    c.excommunicationInstrument act p kind imposedAt ∧ c.operativeExcommunicationThrough act p time

def VoterEligibilityFacts.excommunicatedBySentence (c : VoterEligibilityFacts)
    (p : PhysicalPersonId) (time : Instant) : Prop :=
  ExcommunicationThroughCanon171n3 c p time .judicialSentence

def VoterEligibilityFacts.excommunicatedByDecree (c : VoterEligibilityFacts)
    (p : PhysicalPersonId) (time : Instant) : Prop :=
  ExcommunicationThroughCanon171n3 c p time .imposingDecree ∨
  ExcommunicationThroughCanon171n3 c p time .declaringDecree

def VoterEligibilityFacts.notoriousDefection (c : VoterEligibilityFacts)
    (p : PhysicalPersonId) (time : Instant) : Prop :=
  c.defectedFromChurchCommunion p time ∧ c.defectionFromChurchCommunionNotorious p time

inductive ExcludedByCanon171 (c : VoterEligibilityFacts)
    (p : PhysicalPersonId) (time : Instant) : Prop where
  | incapable : ¬ c.capableOfHumanAct p time →
      ExcludedByCanon171 c p time
  | noActiveVoice : ¬ c.activeVoice p c.election.college c.election.event.id
      time → ExcludedByCanon171 c p time
  | sentenced : c.excommunicatedBySentence p time →
      ExcludedByCanon171 c p time
  | decreed : c.excommunicatedByDecree p time →
      ExcludedByCanon171 c p time
  | defected : c.notoriousDefection p time →
      ExcludedByCanon171 c p time

theorem incapable_person_is_excluded_from_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId) (time : Instant)
    (incapable : ¬ c.capableOfHumanAct p time) :
    ExcludedByCanon171 c p time := .incapable incapable

theorem person_without_active_voice_is_excluded_from_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId) (time : Instant)
    (absent : ¬ c.activeVoice p c.election.college c.election.event.id time) :
    ExcludedByCanon171 c p time := .noActiveVoice absent

theorem sentenced_excommunicated_person_is_excluded_from_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId) (time : Instant)
    (sentence : c.excommunicatedBySentence p time) :
    ExcludedByCanon171 c p time := .sentenced sentence

theorem decreed_excommunicated_person_is_excluded_from_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId) (time : Instant)
    (decree : c.excommunicatedByDecree p time) :
    ExcludedByCanon171 c p time := .decreed decree

theorem notorious_defection_excludes_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId) (time : Instant)
    (defection : c.notoriousDefection p time) :
    ExcludedByCanon171 c p time := .defected defection

theorem no_listed_ground_precludes_canon171_exclusion
    (c : VoterEligibilityFacts) (p : PhysicalPersonId) (time : Instant)
    (capable : c.capableOfHumanAct p time)
    (voice : c.activeVoice p c.election.college c.election.event.id time)
    (noSentence : ¬ c.excommunicatedBySentence p time)
    (noDecree : ¬ c.excommunicatedByDecree p time)
    (noDefection : ¬ c.notoriousDefection p time) :
    ¬ ExcludedByCanon171 c p time := by
  intro exclusion
  cases exclusion with
  | incapable h => exact h capable
  | noActiveVoice h => exact h voice
  | sentenced h => exact noSentence h
  | decreed h => exact noDecree h
  | defected h => exact noDefection h

def ExcludedAtActualCastByCanon171 (c : VoterEligibilityFacts) (p : PhysicalPersonId) (vote : ActId) : Prop :=
  vote ∈ c.election.ballotActsBy p ∧ ∃ event time,
    c.election.facts.actEvent vote = some event ∧ c.election.facts.facts.eventOccurred event time ∧
    ExcludedByCanon171 c p time

def NullVoteByCanon171 (c : VoterEligibilityFacts) (p : PhysicalPersonId) (vote : ActId) : Prop :=
  vote ∈ c.election.ballotActsBy p ∧ ∃ castEvent castTime admittedAt,
    c.election.facts.actEvent vote = some castEvent ∧ c.election.facts.facts.eventOccurred castEvent castTime ∧
    ActualAdmissionByCanon169 c.election p admittedAt ∧ admittedAt.tick ≤ castTime.tick ∧
    ExcludedByCanon171 c p castTime

theorem excluded_voter_vote_null (c : VoterEligibilityFacts) (p : PhysicalPersonId) (vote : ActId)
    (cast : vote ∈ c.election.ballotActsBy p) (event : EventId) (castTime admittedAt : Instant)
    (linked : c.election.facts.actEvent vote = some event) (actual : c.election.facts.facts.eventOccurred event castTime)
    (admitted : ActualAdmissionByCanon169 c.election p admittedAt) (before : admittedAt.tick ≤ castTime.tick)
    (excluded : ExcludedByCanon171 c p castTime) : NullVoteByCanon171 c p vote :=
  ⟨cast,event,castTime,admittedAt,linked,actual,admitted,before,excluded⟩

/-- C.171 §2 removes the actual null votes from the decisive scrutiny. The
required number after removal is supplied by an identified applicable legal
rule, not an absolute majority imposed independently of that rule. -/
structure ExcludedVoteTally where
  eligibility : VoterEligibilityFacts
  winner : PhysicalPersonId
  scrutiny : EventId
  resultEvent : EventId
  resultTime : Instant
  resultOccurred : eligibility.election.facts.facts.eventOccurred resultEvent resultTime
  resultIdentifiesWinner : EventId → EventId → EventId → PhysicalPersonId → Prop
  sameResult : resultIdentifiesWinner resultEvent eligibility.election.event.id scrutiny winner
  scrutinyLinked : eligibility.election.scrutinyOfElection scrutiny eligibility.election.event.id
  ballots : List ActId
  ballotsDistinct : ballots.Nodup
  countedInScrutiny : ActId → EventId → EventId → Prop
  ballotsExactly : ∀ ballot, ballot ∈ ballots ↔
    (∃ p, ballot ∈ eligibility.election.ballotActsBy p) ∧
    eligibility.election.ballotScrutiny ballot = scrutiny ∧
    countedInScrutiny ballot eligibility.election.event.id scrutiny
  creditedTo : ActId → PhysicalPersonId
  nullBallots : List ActId
  nullDistinct : nullBallots.Nodup
  nullExactly : ∀ ballot, ballot ∈ nullBallots ↔ ballot ∈ ballots ∧
    ∃ p, NullVoteByCanon171 eligibility p ballot
  ruleVersion : VersionId
  ruleApplicable : VersionId → EventId → EventId → Instant → Prop
  legalRuleApplies : ruleApplicable ruleVersion eligibility.election.event.id scrutiny resultTime
  required : Nat
  ruleRequiresNumber : VersionId → EventId → EventId → PhysicalPersonId → List ActId → Nat → Prop
  requiredAfterRemoval : ruleRequiresNumber ruleVersion eligibility.election.event.id scrutiny winner
    (ballots.filter (fun ballot => ballot ∉ nullBallots)) required
  evidentInsufficiencyFinding : Prop
  evidenceReviewComplete : Prop
  findingSound : evidentInsufficiencyFinding →
    ((ballots.filter (fun ballot => ballot ∉ nullBallots ∧ creditedTo ballot = winner)).length < required)

def RemainingWinnerVotesByCanon171 (c : ExcludedVoteTally) : Nat :=
  (c.ballots.filter (fun ballot => ballot ∉ c.nullBallots ∧ c.creditedTo ballot = c.winner)).length

def InvalidByCanon171p2 (c : ExcludedVoteTally) : Prop :=
  c.nullBallots ≠ [] ∧ c.evidentInsufficiencyFinding

def Canon171NoEvidentException (c : ExcludedVoteTally) : Prop :=
  c.nullBallots = [] ∨ c.required ≤ RemainingWinnerVotesByCanon171 c ∨
  (c.evidenceReviewComplete ∧ ¬ c.evidentInsufficiencyFinding)

theorem enough_votes_after_subtraction_precludes_canon171_exception
    (c : ExcludedVoteTally) (enough : c.required ≤ RemainingWinnerVotesByCanon171 c) :
    Canon171NoEvidentException c := Or.inr (Or.inl enough)

theorem sound_evident_insufficiency_triggers_canon171_exception
    (c : ExcludedVoteTally) (null : c.nullBallots ≠ []) (finding : c.evidentInsufficiencyFinding) :
    InvalidByCanon171p2 c ∧ ¬ Canon171NoEvidentException c ∧ RemainingWinnerVotesByCanon171 c < c.required := by
  have insufficient : RemainingWinnerVotesByCanon171 c < c.required := c.findingSound finding
  refine ⟨⟨null,finding⟩,?_,insufficient⟩
  rintro (none | enough | ⟨_,noFinding⟩)
  · exact null none
  · exact (Nat.not_lt_of_ge enough) insufficient
  · exact noFinding finding

/-- More than one third overlooked is `electors < 3 * overlooked`.
Actual attendance of all those overlooked defeats this invalidity route. -/
def MoreThanOneThirdOverlooked (c : ElectionCase) : Prop :=
  c.electors < 3 * c.overlooked

def AllOverlookedPresent (c : ElectionCase) : Prop :=
  ∀ p, p ∈ c.overlookedRoster → c.actuallyPresent p

inductive InvalidByCanon166p3 (c : ElectionCase) : Prop where
  | excessiveOmission : MoreThanOneThirdOverlooked c →
      ¬ AllOverlookedPresent c → InvalidByCanon166p3 c

theorem more_than_third_overlooked_and_some_absent_invalidates (c : ElectionCase)
    (many : MoreThanOneThirdOverlooked c) (p : PhysicalPersonId)
    (overlooked : p ∈ c.overlookedRoster) (absent : ¬ c.actuallyPresent p) :
    InvalidByCanon166p3 c :=
  InvalidByCanon166p3.excessiveOmission many (fun allPresent => absent (allPresent p overlooked))

theorem more_than_third_absent_invalidates (c : ElectionCase)
    (many : MoreThanOneThirdOverlooked c) (someAbsent : ¬ AllOverlookedPresent c) :
    InvalidByCanon166p3 c := InvalidByCanon166p3.excessiveOmission many someAbsent

theorem attendance_of_all_overlooked_prevents_canon166p3_invalidity
    (c : ElectionCase) (allPresent : AllOverlookedPresent c) :
    ¬ InvalidByCanon166p3 c := by
  intro invalid
  cases invalid with
  | excessiveOmission _ absent => exact absent allPresent

theorem exactly_one_third_not_more_than_third (c : ElectionCase)
    (equal : c.electors = 3 * c.overlooked) :
    ¬ MoreThanOneThirdOverlooked c := by
  simp [MoreThanOneThirdOverlooked, equal]

theorem exactly_one_third_cannot_trigger_canon166p3 (c : ElectionCase)
    (equal : c.electors = 3 * c.overlooked) :
    ¬ InvalidByCanon166p3 c := by
  intro invalid
  cases invalid with
  | excessiveOmission many _ =>
    exact exactly_one_third_not_more_than_third c equal many

/-- C.173 §1 requires two distinct tellers from the college, designated
before the election begins. -/
structure TellerDesignationPlan where
  college : InstitutionId
  election : EventId
  planned : InstitutionId → EventId → Prop

def TellerDesignationDutyByCanon173p1 (c : TellerDesignationPlan) : Prop :=
  c.planned c.college c.election

structure TellersCase where
  election : ElectionCase
  plan : TellerDesignationPlan
  sameCollege : plan.college = election.college
  sameElection : plan.election = election.event.id
  designates : ActId → PhysicalPersonId → EventId → Instant → Prop
  competentDesignation : ActId → InstitutionId → Instant → Prop
  tellers : List PhysicalPersonId
  distinctTellers : tellers.Nodup
  tellersExactly : ∀ p, p ∈ tellers ↔ ∃ act event time,
    election.facts.actEvent act = some event ∧ election.facts.facts.eventOccurred event time ∧
    designates act p election.event.id time ∧ competentDesignation act election.college time ∧
    election.memberAt p election.college time ∧ time.tick < election.event.occurredAt.tick

def ActualTellerDesignationByCanon173p1 (c : TellersCase) (p : PhysicalPersonId) (before : Instant) : Prop :=
  ∃ act event time, c.election.facts.actEvent act = some event ∧ c.election.facts.facts.eventOccurred event time ∧
    c.designates act p c.election.event.id time ∧ c.competentDesignation act c.election.college time ∧
    c.election.memberAt p c.election.college time ∧ time.tick < c.election.event.occurredAt.tick ∧
    time.tick ≤ before.tick

def Canon173TellersReady (c : TellersCase) : Prop :=
  TellerDesignationDutyByCanon173p1 c.plan ∧ 2 ≤ c.tellers.length

theorem one_teller_does_not_meet_canon173 (c : TellersCase)
    (p : PhysicalPersonId) (onlyOne : c.tellers = [p]) : ¬ Canon173TellersReady c := by
  intro ready
  have enough := ready.2
  rw [onlyOne] at enough
  exact (by decide : ¬ 2 ≤ 1) enough

theorem two_designated_member_tellers_meet_canon173 (c : TellersCase)
    (duty : TellerDesignationDutyByCanon173p1 c.plan) (length : 2 ≤ c.tellers.length) :
    Canon173TellersReady c := ⟨duty,length⟩

theorem listed_teller_has_actual_designation_before_election
    (c : TellersCase) p (listed : p ∈ c.tellers) :
    ActualTellerDesignationByCanon173p1 c p c.election.event.occurredAt := by
  obtain ⟨act,event,time,linked,occurred,designates,competent,member,prior⟩ := (c.tellersExactly p).mp listed
  exact ⟨act,event,time,linked,occurred,designates,competent,member,prior,Nat.le_of_lt prior⟩

/-- The ballot list records the actual votes in this election. The ballots
are linked to its event, so a ballot from another election cannot inflate
the c.173 §3 comparison. -/
structure ElectionTally where
  election : ElectionCase
  scrutiny : EventId
  scrutinyAt : Instant
  scrutinyOccurred : election.facts.facts.eventOccurred scrutiny scrutinyAt
  sameScrutiny : election.scrutinyOfElection scrutiny election.event.id
  participants : List PhysicalPersonId
  participantsDistinct : participants.Nodup
  participatesAsElector : PhysicalPersonId → EventId → EventId → Prop
  participantsExactly : ∀ p, p ∈ participants ↔ participatesAsElector p election.event.id scrutiny
  /-- Actual persons voting in the scrutiny, distinct from the wider
  electoral roster and from the number of papers deposited. -/
  actualVoters : List PhysicalPersonId
  actualVotersDistinct : actualVoters.Nodup
  submittedVoteFor : EventId → PhysicalPersonId → EventId → EventId → Prop
  actualVotersExactly : ∀ p, p ∈ actualVoters ↔ ∃ event time,
    election.facts.facts.eventOccurred event time ∧ submittedVoteFor event p election.event.id scrutiny
  includesAttributedVoters : ∀ p ballot, ballot ∈ election.ballotActsBy p →
    election.ballotScrutiny ballot = scrutiny → p ∈ actualVoters
  /-- All actual received ballot papers, including blank, disputed and null
  papers. An anonymous or uncredited paper need not carry a known elector's
  valid vote. -/
  ballots : List ActId
  distinctBallots : ballots.Nodup
  receivedPaper : ActId → EventId → EventId → Prop
  ballotsExactly : ∀ ballot, ballot ∈ ballots ↔ receivedPaper ballot election.event.id scrutiny
  ballotsLinked : ∀ ballot ∈ ballots, election.ballotOfElection ballot election.event.id ∧
    ∃ event time, election.facts.actEvent ballot = some event ∧ election.facts.facts.eventOccurred event time

inductive IneffectiveByCanon173p3 (c : ElectionTally) : Prop where
  | excessBallots : c.actualVoters.length < c.ballots.length →
      IneffectiveByCanon173p3 c

theorem excess_votes_make_balloting_ineffective (c : ElectionTally)
    (excess : c.actualVoters.length < c.ballots.length) :
    IneffectiveByCanon173p3 c :=
  IneffectiveByCanon173p3.excessBallots excess

theorem equal_ballots_and_electors_not_excessive (c : ElectionTally)
    (equal : c.ballots.length = c.actualVoters.length) :
    ¬ IneffectiveByCanon173p3 c := by
  intro ineffective
  cases ineffective with
  | excessBallots excess =>
    rw [equal] at excess
    exact (Nat.lt_irrefl _) excess

/-- C.174 §2 invalidates an election by compromise of an all-cleric college
if one commissioned elector lacks ordination. The commission list need not
consist of college members. -/
structure ClericalCompromiseCase where
  election : ElectionCase
  result : EventId
  resultAt : Instant
  actualResult : election.facts.facts.eventOccurred result resultAt
  compromiseResultFor : EventId → EventId → Prop
  sameOccasion : compromiseResultFor result election.event.id
  commissioners : List PhysicalPersonId
  commissionersDistinct : commissioners.Nodup
  actuallyCommissioned : PhysicalPersonId → EventId → Prop
  commissionersExactly : ∀ p, p ∈ commissioners ↔ actuallyCommissioned p election.event.id

def AllClericalBodyByCanon174p2 (c : ClericalCompromiseCase) : Prop :=
  (∃ p, c.election.memberAt p c.election.college c.resultAt) ∧
  ∀ p, c.election.memberAt p c.election.college c.resultAt →
    c.election.facts.facts.hasStatus p .cleric c.resultAt

def CommissionerOrdinationDutyByCanon174p2 (c : ClericalCompromiseCase) (p : PhysicalPersonId) : Prop :=
  AllClericalBodyByCanon174p2 c ∧ p ∈ c.commissioners

inductive InvalidByCanon174p2 (c : ClericalCompromiseCase) : Prop where
  | unordainedCommissioner : (p : PhysicalPersonId) → CommissionerOrdinationDutyByCanon174p2 c p →
      ¬ c.election.facts.facts.ordainedAt p c.resultAt → InvalidByCanon174p2 c

theorem unordained_compromise_elector_invalidates (c : ClericalCompromiseCase)
    (p : PhysicalPersonId) (allClerical : AllClericalBodyByCanon174p2 c) (commissioned : p ∈ c.commissioners)
    (notOrdained : ¬ c.election.facts.facts.ordainedAt p c.resultAt) : InvalidByCanon174p2 c :=
  InvalidByCanon174p2.unordainedCommissioner p ⟨allClerical,commissioned⟩ notOrdained

theorem all_commissioners_ordained_excludes_canon174p2_invalidity (c : ClericalCompromiseCase)
    (ordained : ∀ p ∈ c.commissioners, c.election.facts.facts.ordainedAt p c.resultAt) : ¬ InvalidByCanon174p2 c := by
  rintro ⟨p,duty,notOrdained⟩
  exact notOrdained (ordained p duty.2)

theorem mixed_body_excludes_canon174p2_invalidity (c : ClericalCompromiseCase)
    (p : PhysicalPersonId) (member : c.election.memberAt p c.election.college c.resultAt)
    (notCleric : ¬ c.election.facts.facts.hasStatus p .cleric c.resultAt) : ¬ InvalidByCanon174p2 c := by
  rintro ⟨_,duty,_⟩
  exact notCleric (duty.1.2 p member)

/-- C.181 §2 classifies the actual ballot's wording and the impediment
at its casting; the two conditional formula effects are not inferred from
an arbitrary summary of the candidate. -/
inductive PostulationFormula where
  | postulate | equivalentPostulate | electOrPostulate | equivalentAlternative | other
  deriving DecidableEq, Repr

structure PostulationVoteCase where
  vote : VoteCase
  proposed : PhysicalPersonId
  office : OfficeId
  castAt : Instant
  castEvent : EventId
  actualCast : vote.election.facts.actEvent vote.ballot = some castEvent
  castOccurred : vote.election.facts.facts.eventOccurred castEvent castAt
  actualChoice : vote.choiceAttributed vote.ballot proposed
  formula : PostulationFormula
  formulaRecorded : ActId → PostulationFormula → Prop
  actualFormula : formulaRecorded vote.ballot formula
  intendedAsPostulation : ActId → PhysicalPersonId → OfficeId → Prop
  impedimentPreventsElection : PhysicalPersonId → EventId → OfficeId → Instant → Prop
  impedimentReviewComplete : Prop
  voterLegallyEntitled : PhysicalPersonId → EventId → OfficeId → Instant → Prop

inductive Canon181BallotEffect where
  | election | postulation | neither
  deriving DecidableEq, Repr

inductive Canon181FormulaEffect (c : PostulationVoteCase) :
    Canon181BallotEffect → Prop where
  | expressPostulation : (c.formula = .postulate ∨ c.formula = .equivalentPostulate) →
      Canon181FormulaEffect c .postulation
  | alternativeElection :
      (c.formula = .electOrPostulate ∨ c.formula = .equivalentAlternative) →
      c.impedimentReviewComplete →
      ¬ c.impedimentPreventsElection c.proposed c.vote.election.event.id c.office c.castAt →
      Canon181FormulaEffect c .election
  | alternativePostulation :
      (c.formula = .electOrPostulate ∨ c.formula = .equivalentAlternative) →
      c.impedimentPreventsElection c.proposed c.vote.election.event.id c.office c.castAt →
      Canon181FormulaEffect c .postulation

def PostulationWordingDutyByCanon181p2 (c : PostulationVoteCase) : Prop :=
  c.intendedAsPostulation c.vote.ballot c.proposed c.office

def PostulationWordingCompliesByCanon181p2 (c : PostulationVoteCase) : Prop :=
  PostulationWordingDutyByCanon181p2 c → Canon181FormulaEffect c .postulation

/-- Formula classification is local. Crediting a vote toward the tally
also requires the actual voter's entitlement and valid form under c.172. -/
def EffectivePostulationVoteByCanon181p2 (c : PostulationVoteCase) : Prop :=
  Canon181FormulaEffect c .postulation ∧ Canon172ValidForm c.vote ∧
  c.voterLegallyEntitled c.vote.voter c.vote.election.event.id c.office c.castAt

theorem explicit_postulation_formula_has_postulation_effect
    (c : PostulationVoteCase) (formula : c.formula = .postulate) :
    Canon181FormulaEffect c .postulation :=
  .expressPostulation (Or.inl formula)

theorem alternative_formula_without_impediment_elects
    (c : PostulationVoteCase) (formula : c.formula = .electOrPostulate)
    (review : c.impedimentReviewComplete)
    (noImpediment : ¬ c.impedimentPreventsElection c.proposed c.vote.election.event.id c.office c.castAt) :
    Canon181FormulaEffect c .election :=
  .alternativeElection (Or.inl formula) review noImpediment

theorem alternative_formula_with_impediment_postulates
    (c : PostulationVoteCase) (formula : c.formula = .electOrPostulate)
    (impediment : c.impedimentPreventsElection c.proposed c.vote.election.event.id c.office c.castAt) :
    Canon181FormulaEffect c .postulation :=
  .alternativePostulation (Or.inl formula) impediment

/-- The denominator in c.181 §1 is a legal reading of suffragiorum.
A particular rule may count valid votes only. Preserve both conditional
readings without silently choosing one for a universal case. -/
inductive PostulationDenominator where
  | castVotes | validVotes
  deriving DecidableEq, Repr

structure PostulationTally where
  election : ElectionCase
  scrutiny : EventId
  scrutinyAt : Instant
  scrutinyOccurred : election.facts.facts.eventOccurred scrutiny scrutinyAt
  sameElection : election.scrutinyOfElection scrutiny election.event.id
  candidate : PhysicalPersonId
  office : OfficeId
  castBallots : List ActId
  validBallots : List ActId
  postulationBallots : List ActId
  castDistinct : castBallots.Nodup
  validDistinct : validBallots.Nodup
  postulationDistinct : postulationBallots.Nodup
  castVoteInScrutiny : ActId → EventId → Prop
  validVoteInScrutiny : ActId → EventId → Prop
  voteCaseFor : ActId → Option PostulationVoteCase
  voteCaseCoherent : ∀ ballot voteCase, voteCaseFor ballot = some voteCase →
    voteCase.vote.ballot = ballot ∧ voteCase.vote.election = election ∧ voteCase.office = office
  validVoteCasesComplete : ∀ ballot ∈ validBallots, ∃ voteCase, voteCaseFor ballot = some voteCase
  castExactly : ∀ ballot, ballot ∈ castBallots ↔
    ∃ voter, ballot ∈ election.ballotActsBy voter ∧ election.ballotScrutiny ballot = scrutiny ∧
      castVoteInScrutiny ballot scrutiny
  validExactly : ∀ ballot, ballot ∈ validBallots ↔
    ballot ∈ castBallots ∧ validVoteInScrutiny ballot scrutiny
  postulationExactly : ∀ ballot, ballot ∈ postulationBallots ↔
    ballot ∈ validBallots ∧ ∃ voteCase, voteCaseFor ballot = some voteCase ∧
      voteCase.vote.election.ballotScrutiny ballot = scrutiny ∧ voteCase.office = office ∧
      voteCase.proposed = candidate ∧ EffectivePostulationVoteByCanon181p2 voteCase
  tallyReviewComplete : Prop
  reading : PostulationDenominator
  readingEstablished : PostulationDenominator → InstitutionId → EventId → OfficeId → Prop

def PostulationTally.effectivePostulationVoteFor (c : PostulationTally)
    (ballot : ActId) (scrutiny : EventId) (office : OfficeId) (candidate : PhysicalPersonId) : Prop :=
  ∃ voteCase, c.voteCaseFor ballot = some voteCase ∧
    voteCase.vote.election.ballotScrutiny ballot = scrutiny ∧ voteCase.office = office ∧
    voteCase.proposed = candidate ∧ EffectivePostulationVoteByCanon181p2 voteCase

def PostulationTally.denominator (c : PostulationTally) (reading : PostulationDenominator) : Nat :=
  match reading with
  | .castVotes => c.castBallots.length
  | .validVotes => c.validBallots.length

def Canon181ThresholdByReading (c : PostulationTally) (reading : PostulationDenominator) : Prop :=
  0 < c.denominator reading ∧ 2 * c.denominator reading ≤ 3 * c.postulationBallots.length

def Canon181PostulationHasForce (c : PostulationTally) : Prop :=
  c.tallyReviewComplete ∧ c.readingEstablished c.reading c.election.college c.scrutiny c.office ∧
  Canon181ThresholdByReading c c.reading

theorem exact_two_thirds_suffices_for_postulation (c : PostulationTally)
    (review : c.tallyReviewComplete)
    (reading : c.readingEstablished c.reading c.election.college c.scrutiny c.office)
    (nonempty : 0 < c.denominator c.reading)
    (exactVotes : 2 * c.denominator c.reading = 3 * c.postulationBallots.length) :
    Canon181PostulationHasForce c :=
  ⟨review,reading,nonempty,Nat.le_of_eq exactVotes⟩

theorem below_two_thirds_cannot_force_postulation (c : PostulationTally)
    (below : 3 * c.postulationBallots.length < 2 * c.denominator c.reading) :
    ¬ Canon181PostulationHasForce c := fun force => (Nat.not_le_of_gt below) force.2.2.2


end CanonLaw.Stage4.ElectionBasics
