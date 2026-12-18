import CanonLaw.BookVII.ProceduralRules

namespace CanonLaw.BookVII.ProceduralRules

/-- c.1609 §1: the collegiate president fixes the meeting date and time;
deliberation ordinarily occurs at the tribunal seat, with a particular-cause
exception for another place. -/
structure DeliberationSchedule where
  collegiate : Bool
  presidentFixedDateAndTime : Bool
  atTribunalSeat : Bool
  particularCauseForOtherPlace : Bool
  deriving DecidableEq, Repr

def deliberationScheduleValid (s : DeliberationSchedule) : Prop :=
  s.collegiate = true → s.presidentFixedDateAndTime = true ∧
    (s.atTribunalSeat = true ∨ s.particularCauseForOtherPlace = true)

theorem canon1609p1_valid_schedule_has_date_and_proper_place
    (s : DeliberationSchedule) (h : deliberationScheduleValid s)
    (hc : s.collegiate = true) :
    s.presidentFixedDateAndTime = true ∧
      (s.atTribunalSeat = true ∨ s.particularCauseForOtherPlace = true) := h hc

/-- c.1609 §§2-3: the record keeps each judge's written conclusions and legal
and factual reasons secret; discussion begins with the relator under the
president's direction after invocation, and settles the dispositive part. -/
structure CollegiateDeliberation where
  writtenConclusions : Bool
  lawAndFactReasons : Bool
  secretRecord : Bool
  divineNameInvoked : Bool
  relatorBegins : Bool
  presidentDirects : Bool
  dispositivePartSettled : Bool
  judgeMayRecedeFromConclusion : Bool
  deriving DecidableEq, Repr

def collegiateDeliberationValid (d : CollegiateDeliberation) : Prop :=
  d.writtenConclusions = true ∧ d.lawAndFactReasons = true ∧
  d.secretRecord = true ∧ d.divineNameInvoked = true ∧
  d.relatorBegins = true ∧ d.presidentDirects = true ∧
  d.dispositivePartSettled = true ∧ d.judgeMayRecedeFromConclusion = true

theorem canon1609p2_secret_record_preserves_written_conclusions_and_reasons
    (d : CollegiateDeliberation) (h : collegiateDeliberationValid d) :
    d.writtenConclusions = true ∧ d.lawAndFactReasons = true ∧ d.secretRecord = true :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem canon1609p3_discussion_has_relatored_order_and_presidential_direction
    (d : CollegiateDeliberation) (h : collegiateDeliberationValid d) :
    d.divineNameInvoked = true ∧ d.relatorBegins = true ∧
    d.presidentDirects = true ∧ d.dispositivePartSettled = true :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

def dissentTransmissionAllowed (dissent appealMade : Bool) : Bool := !dissent || appealMade

theorem canon1609p4_judge_may_recede_during_discussion
    (d : CollegiateDeliberation) (h : collegiateDeliberationValid d) :
    d.judgeMayRecedeFromConclusion = true := h.2.2.2.2.2.2.2

theorem canon1609p4_dissenting_judge_may_claim_transmission_on_appeal
    (appealMade : Bool)
    (h : dissentTransmissionAllowed true appealMade = true) : appealMade = true := by
  cases appealMade <;> simp [dissentTransmissionAllowed] at h ⊢

def deliberationDeferralAllowed (firstDiscussionNoDecision : Bool) (days : Nat)
    (canon1600InstructionMustBeCompleted : Bool) : Bool :=
  !firstDiscussionNoDecision || decide (days ≤ 7) || canon1600InstructionMustBeCompleted

theorem canon1609p5_more_than_week_deferral_requires_instruction
    (days : Nat)
    (h : deliberationDeferralAllowed true days false = true)
    (hlate : 7 < days) : False := by
  simp [deliberationDeferralAllowed] at h
  omega

inductive SentenceAuthorship where
  | singleJudge (judgeWrote : Bool)
  | collegiate (relatorWrote drawsFromDiscussion judgesApproved majorityFixedReasons : Bool)
  deriving DecidableEq, Repr

def sentenceAuthorshipValid : SentenceAuthorship → Bool
  | .singleJudge wrote => wrote
  | .collegiate wrote discussion approved majorityReasons =>
      wrote && (discussion || majorityReasons) && approved

theorem canon1610p1_single_judge_authors_own_sentence
    (h : sentenceAuthorshipValid (.singleJudge false) = true) : False := by
  simp [sentenceAuthorshipValid] at h

theorem canon1610p2_collegiate_draft_is_relatored_and_approved
    (wrote discussion approved majorityReasons : Bool)
    (h : sentenceAuthorshipValid
      (.collegiate wrote discussion approved majorityReasons) = true) :
    wrote = true ∧ (discussion = true ∨ majorityReasons = true) ∧ approved = true := by
  cases wrote <;> cases discussion <;> cases approved <;> cases majorityReasons <;>
    simp [sentenceAuthorshipValid] at h ⊢

def sentenceIssuedWithinPermittedPeriod (withinCalendarMonth graveCollegiateExtension : Bool) : Bool :=
  withinCalendarMonth || graveCollegiateExtension

theorem canon1610p3_late_issuance_requires_grave_collegiate_extension
    (extension : Bool)
    (h : sentenceIssuedWithinPermittedPeriod false extension = true) : extension = true := by
  cases extension <;> simp [sentenceIssuedWithinPermittedPeriod] at h ⊢

/-- These are four substantive and independently required elements of the
dispositive sentence: resolve each doubt; determine obligations and their
fulfilment; state legal and factual reasons; decide costs. -/
structure SentenceSubstance where
  doubtsResolved : Bool
  obligationsDetermined : Bool
  fulfilmentDetermined : Bool
  lawReasonsStated : Bool
  factReasonsStated : Bool
  costsDetermined : Bool
  deriving DecidableEq, Repr

def sentenceSubstanceComplete (s : SentenceSubstance) : Prop :=
  s.doubtsResolved = true ∧ s.obligationsDetermined = true ∧
  s.fulfilmentDetermined = true ∧ s.lawReasonsStated = true ∧
  s.factReasonsStated = true ∧ s.costsDetermined = true

theorem canon1611main_sentence_has_all_dispositive_elements
    (s : SentenceSubstance) (h : sentenceSubstanceComplete s) :
    s.doubtsResolved = true ∧ s.obligationsDetermined = true ∧
      s.fulfilmentDetermined = true ∧ s.lawReasonsStated = true ∧
      s.factReasonsStated = true ∧ s.costsDetermined = true := h

theorem canon1611i1_sentence_resolves_each_doubt
    (s : SentenceSubstance) (h : sentenceSubstanceComplete s) : s.doubtsResolved = true := h.1

theorem canon1611i2_sentence_determines_obligations_and_fulfilment
    (s : SentenceSubstance) (h : sentenceSubstanceComplete s) :
    s.obligationsDetermined = true ∧ s.fulfilmentDetermined = true := ⟨h.2.1, h.2.2.1⟩

theorem canon1611i3_sentence_states_legal_and_factual_reasons
    (s : SentenceSubstance) (h : sentenceSubstanceComplete s) :
    s.lawReasonsStated = true ∧ s.factReasonsStated = true := ⟨h.2.2.2.1, h.2.2.2.2.1⟩

theorem canon1611i4_sentence_determines_litigation_costs
    (s : SentenceSubstance) (h : sentenceSubstanceComplete s) : s.costsDetermined = true := h.2.2.2.2.2

structure SentenceFormalParts where
  tribunalAndParticipantsIdentified : Bool
  factsConclusionsAndDoubtsRecited : Bool
  reasonsBeforeDispositivePart : Bool
  dateAndPlaceRecorded : Bool
  judgesAndNotarySigned : Bool
  deriving DecidableEq, Repr

def sentenceFormalPartsComplete (f : SentenceFormalParts) : Prop :=
  f.tribunalAndParticipantsIdentified = true ∧
  f.factsConclusionsAndDoubtsRecited = true ∧
  f.reasonsBeforeDispositivePart = true ∧ f.dateAndPlaceRecorded = true ∧
  f.judgesAndNotarySigned = true

theorem canon1612p1_sentence_identifies_tribunal_and_participants
    (f : SentenceFormalParts) (h : sentenceFormalPartsComplete f) :
    f.tribunalAndParticipantsIdentified = true := h.1

theorem canon1612p2_sentence_recites_facts_conclusions_and_doubts
    (f : SentenceFormalParts) (h : sentenceFormalPartsComplete f) :
    f.factsConclusionsAndDoubtsRecited = true := h.2.1

theorem canon1612p3_reasons_precede_dispositive_part
    (f : SentenceFormalParts) (h : sentenceFormalPartsComplete f) :
    f.reasonsBeforeDispositivePart = true := h.2.2.1

theorem canon1612p4_sentence_has_date_place_and_signatures
    (f : SentenceFormalParts) (h : sentenceFormalPartsComplete f) :
    f.dateAndPlaceRecorded = true ∧ f.judgesAndNotarySigned = true := ⟨h.2.2.2.1, h.2.2.2.2⟩

def interlocutorySentenceFormAllowed (interlocutory adaptedToDefinitiveRules : Bool) : Bool :=
  !interlocutory || adaptedToDefinitiveRules

theorem canon1613_interlocutory_sentence_adapts_definitive_rules
    (adapted : Bool)
    (h : interlocutorySentenceFormAllowed true adapted = true) : adapted = true := by
  cases adapted <;> simp [interlocutorySentenceFormAllowed] at h ⊢

end CanonLaw.BookVII.ProceduralRules
