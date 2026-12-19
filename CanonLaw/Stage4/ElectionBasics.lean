import CanonLaw.Core.Coherence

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
  admitted : PhysicalPersonId → Prop
  titleConfersVote : PhysicalPersonId → String → Prop
  ballotActsBy : PhysicalPersonId → List ActId
  ballotRound : ActId → Nat
  ballotsByDistinct : ∀ p, (ballotActsBy p).Nodup
  ballotOfElection : ActId → EventId → Prop
  ballotActors : ∀ p ballot, ballot ∈ ballotActsBy p →
    facts.facts.participant ballot (.physical p) .actor
  ballotsLinked : ∀ p ballot, ballot ∈ ballotActsBy p →
    ballotOfElection ballot event.id
  freedomActuallyImpeded : EventId → Prop
  electorRoster : List PhysicalPersonId
  rosterDistinct : electorRoster.Nodup
  rosterComplete : ∀ p, member p college ↔ p ∈ electorRoster
  electors : Nat
  electorsMatchRoster : electors = electorRoster.length
  overlookedRoster : List PhysicalPersonId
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

/-- C.169 is a necessary validity condition, not sufficient validity of an
election. -/
def Canon169MemberAdmission (c : ElectionCase) : Prop :=
  ∀ p, c.admitted p → c.member p c.college

inductive InvalidByCanon169 (c : ElectionCase) : Prop where
  | outsiderAdmitted : (p : PhysicalPersonId) → c.admitted p →
      ¬ c.member p c.college → InvalidByCanon169 c

theorem admitted_nonmember_violates_canon169 (c : ElectionCase)
    (p : PhysicalPersonId) (admitted : c.admitted p)
    (outsider : ¬ c.member p c.college) :
    ¬ Canon169MemberAdmission c := by
  intro condition
  exact outsider (condition p admitted)

theorem admitted_nonmember_invalidates_under_canon169 (c : ElectionCase)
    (p : PhysicalPersonId) (admitted : c.admitted p)
    (outsider : ¬ c.member p c.college) :
    InvalidByCanon169 c :=
  InvalidByCanon169.outsiderAdmitted p admitted outsider

theorem member_only_admission_excludes_canon169_invalidity
    (c : ElectionCase) (condition : Canon169MemberAdmission c) :
    ¬ InvalidByCanon169 c := by
  intro invalid
  cases invalid with
  | outsiderAdmitted p admitted outsider =>
    exact outsider (condition p admitted)

theorem only_members_admitted_meets_canon169 (c : ElectionCase)
    (allMembers : ∀ p, c.admitted p → c.member p c.college) :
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

structure VoteCondition where
  attachedAt : Instant
  content : String

structure VoteCase where
  election : ElectionCase
  ballot : ActId
  voter : PhysicalPersonId
  actor : election.facts.facts.participant ballot (.physical voter) .actor
  linked : election.ballotOfElection ballot election.event.id
  coercedBy : CoercionMethod → Prop
  graveFear : Prop
  fraud : Prop
  coercedToSpecificOrAlternativePersons : Prop
  secret : Prop
  certain : Prop
  absolute : Prop
  determined : Prop
  attachedConditions : List VoteCondition

def Canon172CoercedChoice (c : VoteCase) : Prop :=
  (∃ method, c.coercedBy method) ∧
    (c.graveFear ∨ c.fraud) ∧
    c.coercedToSpecificOrAlternativePersons

def Canon172ValidForm (c : VoteCase) : Prop :=
  ¬ Canon172CoercedChoice c ∧ c.secret ∧ c.certain ∧
    c.absolute ∧ c.determined

inductive InvalidByCanon172 (c : VoteCase) : Prop where
  | coerced : Canon172CoercedChoice c → InvalidByCanon172 c
  | unsecret : ¬ c.secret → InvalidByCanon172 c
  | uncertain : ¬ c.certain → InvalidByCanon172 c
  | conditional : ¬ c.absolute → InvalidByCanon172 c
  | indeterminate : ¬ c.determined → InvalidByCanon172 c

theorem direct_or_indirect_coercion_invalidates_vote (c : VoteCase)
    (method : CoercionMethod) (coerced : c.coercedBy method)
    (fearOrFraud : c.graveFear ∨ c.fraud)
    (directed : c.coercedToSpecificOrAlternativePersons) :
    InvalidByCanon172 c :=
  InvalidByCanon172.coerced ⟨⟨method, coerced⟩, fearOrFraud, directed⟩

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
  | coerced h => exact valid.1 h
  | unsecret h => exact h valid.2.1
  | uncertain h => exact h valid.2.2.1
  | conditional h => exact h valid.2.2.2.1
  | indeterminate h => exact h valid.2.2.2.2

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

/-- C.171 §1 concerns capacity for this election at its occurrence. The
sentence and decree routes are distinct. -/
structure VoterEligibilityFacts where
  election : ElectionCase
  capableOfHumanAct : PhysicalPersonId → Instant → Prop
  activeVoice : PhysicalPersonId → InstitutionId → Instant → Prop
  excommunicatedBySentence : PhysicalPersonId → Instant → Prop
  excommunicatedByDecree : PhysicalPersonId → Instant → Prop
  notoriousDefection : PhysicalPersonId → Instant → Prop

inductive ExcludedByCanon171 (c : VoterEligibilityFacts)
    (p : PhysicalPersonId) : Prop where
  | incapable : ¬ c.capableOfHumanAct p c.election.event.occurredAt →
      ExcludedByCanon171 c p
  | noActiveVoice : ¬ c.activeVoice p c.election.college
      c.election.event.occurredAt → ExcludedByCanon171 c p
  | sentenced : c.excommunicatedBySentence p c.election.event.occurredAt →
      ExcludedByCanon171 c p
  | decreed : c.excommunicatedByDecree p c.election.event.occurredAt →
      ExcludedByCanon171 c p
  | defected : c.notoriousDefection p c.election.event.occurredAt →
      ExcludedByCanon171 c p

theorem incapable_person_is_excluded_from_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId)
    (incapable : ¬ c.capableOfHumanAct p c.election.event.occurredAt) :
    ExcludedByCanon171 c p := .incapable incapable

theorem person_without_active_voice_is_excluded_from_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId)
    (absent : ¬ c.activeVoice p c.election.college c.election.event.occurredAt) :
    ExcludedByCanon171 c p := .noActiveVoice absent

theorem sentenced_excommunicated_person_is_excluded_from_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId)
    (sentence : c.excommunicatedBySentence p c.election.event.occurredAt) :
    ExcludedByCanon171 c p := .sentenced sentence

theorem decreed_excommunicated_person_is_excluded_from_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId)
    (decree : c.excommunicatedByDecree p c.election.event.occurredAt) :
    ExcludedByCanon171 c p := .decreed decree

theorem notorious_defection_excludes_vote
    (c : VoterEligibilityFacts) (p : PhysicalPersonId)
    (defection : c.notoriousDefection p c.election.event.occurredAt) :
    ExcludedByCanon171 c p := .defected defection

theorem no_listed_ground_precludes_canon171_exclusion
    (c : VoterEligibilityFacts) (p : PhysicalPersonId)
    (capable : c.capableOfHumanAct p c.election.event.occurredAt)
    (voice : c.activeVoice p c.election.college c.election.event.occurredAt)
    (noSentence : ¬ c.excommunicatedBySentence p c.election.event.occurredAt)
    (noDecree : ¬ c.excommunicatedByDecree p c.election.event.occurredAt)
    (noDefection : ¬ c.notoriousDefection p c.election.event.occurredAt) :
    ¬ ExcludedByCanon171 c p := by
  intro exclusion
  cases exclusion with
  | incapable h => exact h capable
  | noActiveVoice h => exact h voice
  | sentenced h => exact noSentence h
  | decreed h => exact noDecree h
  | defected h => exact noDefection h

def NullVoteByCanon171 (c : VoterEligibilityFacts)
    (p : PhysicalPersonId) (vote : ActId) : Prop :=
  ExcludedByCanon171 c p ∧ vote ∈ c.election.ballotActsBy p

theorem excluded_voter_vote_null (c : VoterEligibilityFacts)
    (p : PhysicalPersonId) (excluded : ExcludedByCanon171 c p)
    (vote : ActId) (cast : vote ∈ c.election.ballotActsBy p) :
    NullVoteByCanon171 c p vote ∧
      c.election.ballotOfElection vote c.election.event.id :=
  ⟨⟨excluded, cast⟩, c.election.ballotsLinked p vote cast⟩

/-- C.171 §2's exception uses the tally after the excluded vote is removed
and an accepted finding of evident insufficiency. `required` is supplied by
the applicable election rule; c.171 does not itself set a majority. -/
structure ExcludedVoteTally where
  eligibility : VoterEligibilityFacts
  voter : PhysicalPersonId
  excluded : ExcludedByCanon171 eligibility voter
  admitted : eligibility.election.admitted voter
  vote : ActId
  cast : vote ∈ eligibility.election.ballotActsBy voter
  required : Nat
  electedVotesWithExcluded : Nat
  electedVotesWithoutExcluded : Nat
  voteForElected : Prop
  countIfForElected : voteForElected →
    electedVotesWithExcluded = electedVotesWithoutExcluded + 1
  countIfForOther : ¬ voteForElected →
    electedVotesWithExcluded = electedVotesWithoutExcluded
  evidentInsufficiencyFinding : Prop
  findingSound : evidentInsufficiencyFinding → electedVotesWithoutExcluded < required

def Canon171NoEvidentException (c : ExcludedVoteTally) : Prop :=
  ¬ c.evidentInsufficiencyFinding

theorem enough_votes_after_subtraction_precludes_canon171_exception
    (c : ExcludedVoteTally)
    (enough : c.required ≤ c.electedVotesWithoutExcluded) :
    Canon171NoEvidentException c := by
  intro finding
  exact (Nat.not_lt_of_ge enough) (c.findingSound finding)

theorem sound_evident_insufficiency_triggers_canon171_exception
    (c : ExcludedVoteTally)
    (finding : c.evidentInsufficiencyFinding) :
    ¬ Canon171NoEvidentException c ∧
      c.electedVotesWithoutExcluded < c.required :=
  ⟨fun survives => survives finding, c.findingSound finding⟩

/-- More than one third overlooked is `electors < 3 * overlooked`.
Actual attendance of all those overlooked defeats this invalidity route. -/
def MoreThanOneThirdOverlooked (c : ElectionCase) : Prop :=
  c.electors < 3 * c.overlooked

def AllOverlookedPresent (c : ElectionCase) : Prop :=
  c.overlookedActuallyPresent = c.overlooked

inductive InvalidByCanon166p3 (c : ElectionCase) : Prop where
  | excessiveOmission : MoreThanOneThirdOverlooked c →
      ¬ AllOverlookedPresent c → InvalidByCanon166p3 c

theorem more_than_third_absent_invalidates (c : ElectionCase)
    (many : MoreThanOneThirdOverlooked c)
    (someAbsent : ¬ AllOverlookedPresent c) :
    InvalidByCanon166p3 c :=
  InvalidByCanon166p3.excessiveOmission many someAbsent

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
structure TellersCase where
  election : ElectionCase
  tellers : List PhysicalPersonId
  distinctTellers : tellers.Nodup
  designatedAt : Instant

def Canon173TellersReady (c : TellersCase) : Prop :=
  2 ≤ c.tellers.length ∧
  c.designatedAt.tick < c.election.event.occurredAt.tick ∧
  ∀ p ∈ c.tellers, c.election.member p c.election.college

theorem one_teller_does_not_meet_canon173 (c : TellersCase)
    (p : PhysicalPersonId) (onlyOne : c.tellers = [p]) :
    ¬ Canon173TellersReady c := by
  intro ready
  unfold Canon173TellersReady at ready
  rw [onlyOne] at ready
  exact (by decide : ¬ 2 ≤ 1) ready.1

theorem two_designated_member_tellers_meet_canon173 (c : TellersCase)
    (length : 2 ≤ c.tellers.length)
    (before : c.designatedAt.tick < c.election.event.occurredAt.tick)
    (members : ∀ p ∈ c.tellers, c.election.member p c.election.college) :
    Canon173TellersReady c := ⟨length, before, members⟩

/-- The ballot list records the actual votes in this election. The ballots
are linked to its event, so a ballot from another election cannot inflate
the c.173 §3 comparison. -/
structure ElectionTally where
  election : ElectionCase
  ballots : List ActId
  distinctBallots : ballots.Nodup
  ballotsLinked : ∀ ballot ∈ ballots,
    election.ballotOfElection ballot election.event.id

inductive IneffectiveByCanon173p3 (c : ElectionTally) : Prop where
  | excessBallots : c.election.electors < c.ballots.length →
      IneffectiveByCanon173p3 c

theorem excess_votes_make_balloting_ineffective (c : ElectionTally)
    (excess : c.election.electors < c.ballots.length) :
    IneffectiveByCanon173p3 c :=
  IneffectiveByCanon173p3.excessBallots excess

theorem equal_ballots_and_electors_not_excessive (c : ElectionTally)
    (equal : c.ballots.length = c.election.electors) :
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
  commissioners : List PhysicalPersonId
  allCollegeMembersClerics : ∀ p,
    election.member p election.college →
      election.facts.facts.hasStatus p .cleric election.event.occurredAt

inductive InvalidByCanon174p2 (c : ClericalCompromiseCase) : Prop where
  | unordainedCommissioner :
      (p : PhysicalPersonId) → p ∈ c.commissioners →
      ¬ c.election.facts.facts.ordainedAt p c.election.event.occurredAt →
      InvalidByCanon174p2 c

theorem unordained_compromise_elector_invalidates (c : ClericalCompromiseCase)
    (p : PhysicalPersonId) (commissioned : p ∈ c.commissioners)
    (notOrdained : ¬ c.election.facts.facts.ordainedAt p
      c.election.event.occurredAt) :
    InvalidByCanon174p2 c :=
  InvalidByCanon174p2.unordainedCommissioner p commissioned notOrdained

theorem all_commissioners_ordained_excludes_canon174p2_invalidity
    (c : ClericalCompromiseCase)
    (ordained : ∀ p ∈ c.commissioners,
      c.election.facts.facts.ordainedAt p c.election.event.occurredAt) :
    ¬ InvalidByCanon174p2 c := by
  intro invalid
  cases invalid with
  | unordainedCommissioner p member notOrdained =>
    exact notOrdained (ordained p member)

/-- C.181 §1 uses the actual tally: at least two thirds of votes cast are
postulation votes. The nonempty condition prevents a zero-vote postulation. -/
structure PostulationTally where
  election : ElectionCase
  allBallots : List ActId
  postulationBallots : List ActId
  allDistinct : allBallots.Nodup
  postulationDistinct : postulationBallots.Nodup
  nonempty : 0 < allBallots.length
  postulationIncluded : ∀ ballot ∈ postulationBallots,
    ballot ∈ allBallots
  allLinked : ∀ ballot ∈ allBallots,
    election.ballotOfElection ballot election.event.id

def Canon181PostulationHasForce (c : PostulationTally) : Prop :=
  2 * c.allBallots.length ≤ 3 * c.postulationBallots.length

theorem exact_two_thirds_suffices_for_postulation (c : PostulationTally)
    (exact : 2 * c.allBallots.length = 3 * c.postulationBallots.length) :
    Canon181PostulationHasForce c := by
  exact Nat.le_of_eq exact

theorem below_two_thirds_cannot_force_postulation (c : PostulationTally)
    (below : 3 * c.postulationBallots.length < 2 * c.allBallots.length) :
    ¬ Canon181PostulationHasForce c := by
  intro force
  exact (Nat.not_le_of_gt below) force

/-- C.181 §2 classifies an actual ballot formula. An impediment is a fact
about the proposed candidate in this election, not a property of words. -/
inductive PostulationFormula where
  | postulate
  | electOrPostulate
  | other
  deriving DecidableEq, Repr

structure PostulationVoteCase where
  vote : VoteCase
  proposed : PhysicalPersonId
  formula : PostulationFormula
  equivalentToPostulate : Prop
  equivalentToAlternative : Prop
  candidateImpeded : PhysicalPersonId → EventId → Prop

inductive Canon181BallotEffect where
  | election | postulation | neither
  deriving DecidableEq, Repr

inductive Canon181FormulaEffect (c : PostulationVoteCase) :
    Canon181BallotEffect → Prop where
  | expressPostulation : (c.formula = .postulate ∨ c.equivalentToPostulate) →
      Canon181FormulaEffect c .postulation
  | alternativeElection :
      ¬ (c.formula = .postulate ∨ c.equivalentToPostulate) →
      (c.formula = .electOrPostulate ∨ c.equivalentToAlternative) →
      ¬ c.candidateImpeded c.proposed c.vote.election.event.id →
      Canon181FormulaEffect c .election
  | alternativePostulation :
      ¬ (c.formula = .postulate ∨ c.equivalentToPostulate) →
      (c.formula = .electOrPostulate ∨ c.equivalentToAlternative) →
      c.candidateImpeded c.proposed c.vote.election.event.id →
      Canon181FormulaEffect c .postulation

theorem explicit_postulation_formula_has_postulation_effect
    (c : PostulationVoteCase) (formula : c.formula = .postulate) :
    Canon181FormulaEffect c .postulation :=
  .expressPostulation (Or.inl formula)

theorem alternative_formula_without_impediment_elects
    (c : PostulationVoteCase) (formula : c.formula = .electOrPostulate)
    (notPostulate : ¬ c.equivalentToPostulate)
    (noImpediment : ¬ c.candidateImpeded c.proposed c.vote.election.event.id) :
    Canon181FormulaEffect c .election := by
  refine .alternativeElection ?_ (Or.inl formula) noImpediment
  intro first
  rcases first with impossible | equivalent
  · cases formula.symm.trans impossible
  · exact notPostulate equivalent

theorem alternative_formula_with_impediment_postulates
    (c : PostulationVoteCase) (formula : c.formula = .electOrPostulate)
    (notPostulate : ¬ c.equivalentToPostulate)
    (impediment : c.candidateImpeded c.proposed c.vote.election.event.id) :
    Canon181FormulaEffect c .postulation := by
  refine .alternativePostulation ?_ (Or.inl formula) impediment
  intro first
  rcases first with impossible | equivalent
  · cases formula.symm.trans impossible
  · exact notPostulate equivalent

end CanonLaw.Stage4.ElectionBasics
