import CanonLaw.Stage4.PenalLaw

namespace ComprehensiveSemantic.Worker3
open CanonLaw.Stage4.PenalLaw

-- c.1358 §2 original: same actual censure remitter and separate pastoral/penance routes.
def c1358ScopeForBatch007 : CensureRemissionScopeByCanon1358 :=
  ⟨⟨"offender"⟩,⟨"delict"⟩,⟨"censure"⟩,.physical ⟨"remitter"⟩,⟨"remission"⟩,
    fun o d p => o.key = "offender" ∧ d.key = "delict" ∧ p.key = "censure",
    fun a o p r => a = .physical ⟨"remitter"⟩ ∧ o.key = "offender" ∧ p.key = "censure" ∧ r.key = "remission",
    ⟨⟨"offender"⟩,⟨"delict"⟩,fun _ _ => True,fun _ _ => True,fun _ _ => True,fun _ _ => False⟩⟩

def c1358MeasureForBatch007 (measure : AccompanyingMeasureByCanon1358p2) : CensureRemissionAccompanimentByCanon1358p2 :=
  ⟨c1358ScopeForBatch007,measure,⟨"measure"⟩,
    fun a o p r => a = .physical ⟨"remitter"⟩ ∧ o.key = "offender" ∧ p.key = "censure" ∧ r.key = "remission",
    fun o r m _ => o.key = "offender" ∧ r.key = "remission" ∧ m.key = "measure",
    fun _ _ _ => False,
    fun o r m => o.key = "offender" ∧ r.key = "remission" ∧ m.key = "measure"⟩

example : OriginalRemedyAdditionPermittedByCanon1358p2 (c1358MeasureForBatch007 (.pastoral .warning)) :=
  canon1358p2_1983_remitter_may_add_remedy_or_penance _
    ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨⟨rfl,rfl,rfl⟩,Or.inl (by decide)⟩

example : OriginalRemedyAdditionPermittedByCanon1358p2
    { c1358MeasureForBatch007 .penance with appropriatePastoralMeasureForWelfareAndPublicGood := fun _ _ _ _ => False } :=
  canon1358p2_1983_remitter_may_add_remedy_or_penance _
    ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl,rfl⟩

example : ¬ OriginalRemedyAdditionPermittedByCanon1358p2 (c1358MeasureForBatch007 (.pastoral .penalRemedy)) := by
  intro h
  rcases h.2.2 with notRemedy | warranted
  · exact notRemedy rfl
  · exact warranted

example : ¬ OriginalRemedyAdditionPermittedByCanon1358p2
    { c1358MeasureForBatch007 (.pastoral .warning) with actualCensureRemission := fun _ _ _ _ => False } :=
  canon1358p2_1983_competence_without_actual_remission_does_not_establish_route _ id

example : ¬ OriginalRemedyAdditionPermittedByCanon1358p2
    { c1358MeasureForBatch007 .penance with proposedMeasure := ⟨"unrelated"⟩ } := by
  intro h
  have wrong : ("unrelated" : String) = "measure" := h.2.2.2
  contradiction

-- c.1358 §2 revised: actual same-case remitter, nonexclusive independent permissions.
example : PastoralRemedyMayAccompanyRemissionByCanon1358p2
    { c1358MeasureForBatch007 (.pastoral .penalRemedy) with circumstancesWarrantPenalRemedy := fun _ _ _ => True } :=
  canon1358p2_useful_pastoral_remedy_or_penance_may_accompany_remission _
    ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨⟨rfl,rfl,rfl⟩,Or.inr True.intro⟩

example : PastoralRemedyMayAccompanyRemissionByCanon1358p2 (c1358MeasureForBatch007 (.pastoral .warning)) ∧
    PastoralRemedyMayAccompanyRemissionByCanon1358p2 (c1358MeasureForBatch007 .penance) :=
  ⟨⟨⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,⟨⟨rfl,rfl,rfl⟩,Or.inl (by decide)⟩⟩,
    ⟨⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl⟩⟩⟩

example : ¬ PastoralRemedyMayAccompanyRemissionByCanon1358p2
    { c1358MeasureForBatch007 (.pastoral .warning) with base :=
      { c1358ScopeForBatch007 with prospectiveRemitter := .physical ⟨"other"⟩ } } := by
  intro h
  have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"remitter"⟩ := h.1.1.1
  contradiction

example : ¬ PastoralRemedyMayAccompanyRemissionByCanon1358p2
    { c1358MeasureForBatch007 (.pastoral .otherPastoralMeans) with
      appropriatePastoralMeasureForWelfareAndPublicGood := fun _ _ _ _ => False } :=
  fun h => h.2.1

-- c.1359 original: several distinct same-person penalties, particular and general scope.
def c1359CaseForBatch007 (scope : RemissionScopeReviewByCanon1359)
    (concealment : PenaltyConcealmentReviewByCanon1359) : MultiplePenaltyRemissionByCanon1359 :=
  ⟨⟨"offender"⟩,.physical ⟨"remitter"⟩,⟨"remission"⟩,some ⟨"petition"⟩,
    fun o p r => o.key = "offender" ∧ (p.key = "A" ∨ p.key = "B") ∧ r.key = "remission",
    fun a o r => a = .physical ⟨"remitter"⟩ ∧ o.key = "offender" ∧ r.key = "remission",
    fun _ _ _ => True,
    fun r => if r.key = "remission" then scope else .unreviewed,
    fun r p => r.key = "remission" ∧ p.key = "A",
    fun o petition r => o.key = "offender" ∧ petition = some ⟨"petition"⟩ ∧ r.key = "remission",
    fun o petition p => if o.key = "offender" ∧ petition = some ⟨"petition"⟩ then
      if p.key = "B" then concealment else .notConcealedInBadFaith
    else .unreviewed⟩

theorem c1359SeveralForBatch007 (scope : RemissionScopeReviewByCanon1359)
    (concealment : PenaltyConcealmentReviewByCanon1359) :
    SeveralPenaltiesHeldByCanon1359 (c1359CaseForBatch007 scope concealment) :=
  ⟨⟨"A"⟩,⟨"B"⟩,by decide,⟨rfl,Or.inl rfl,rfl⟩,⟨rfl,Or.inr rfl,rfl⟩⟩

example : PenaltyRemittedByCanon1359 (c1359CaseForBatch007 .particular .concealedInBadFaith) ⟨"A"⟩ :=
  canon1359_particular_remission_includes_same_held_expressly_named_penalty _
    _ ⟨rfl,rfl,rfl⟩ True.intro (c1359SeveralForBatch007 _ _) ⟨rfl,Or.inl rfl,rfl⟩ (by decide) ⟨rfl,rfl⟩

example : ¬ PenaltyRemittedByCanon1359 (c1359CaseForBatch007 .particular .notConcealedInBadFaith) ⟨"B"⟩ :=
  canon1359_explicit_remission_does_not_remit_unlisted_penalty _ _ (by decide)
    (fun h => by have conflict : ("B" : String) = "A" := h.2; contradiction)

example : ¬ PenaltyRemittedByCanon1359 (c1359CaseForBatch007 .general .concealedInBadFaith) ⟨"B"⟩ :=
  canon1359_1983_general_remission_excludes_bad_faith_omission _ _ (by decide) (by decide)

example : PenaltyRemittedByCanon1359 (c1359CaseForBatch007 .general .notConcealedInBadFaith) ⟨"B"⟩ :=
  canon1359_general_remission_includes_held_penalty_not_bad_faith_concealed _
    _ ⟨rfl,rfl,rfl⟩ True.intro (c1359SeveralForBatch007 _ _) ⟨rfl,Or.inr rfl,rfl⟩
    (by decide) ⟨rfl,rfl,rfl⟩ (by decide)

example : ¬ PenaltyRemittedByCanon1359 (c1359CaseForBatch007 .general .unreviewed) ⟨"B"⟩ := by
  intro h
  rcases h.2.2.2.2 with particular | general
  · have wrong : RemissionScopeReviewByCanon1359.general = .particular := particular.1
    contradiction
  · have wrong : PenaltyConcealmentReviewByCanon1359.unreviewed = .notConcealedInBadFaith := general.2.2
    contradiction

example : ¬ PenaltyRemittedByCanon1359
    { c1359CaseForBatch007 .general .notConcealedInBadFaith with actualRemissionGrant := fun _ _ _ => False } ⟨"B"⟩ :=
  fun h => h.1

example : ¬ SeveralPenaltiesHeldByCanon1359
    { c1359CaseForBatch007 .general .notConcealedInBadFaith with
      penaltyHeldBeforeRemission := fun _ p _ => p = ⟨"A"⟩ } := by
  intro h
  rcases h with ⟨first,second,distinct,firstHeld,secondHeld⟩
  exact distinct (firstHeld.trans secondHeld.symm)

-- c.1359 revised: same-scope grant and precise concealment, including retained innocent omitted penalty.
example : PenaltyRemittedByCanon1359 (c1359CaseForBatch007 .general .notConcealedInBadFaith) ⟨"B"⟩ :=
  canon1359_general_remission_includes_held_penalty_not_bad_faith_concealed _
    _ ⟨rfl,rfl,rfl⟩ True.intro (c1359SeveralForBatch007 _ _) ⟨rfl,Or.inr rfl,rfl⟩
    (by decide) ⟨rfl,rfl,rfl⟩ (by decide)

example : ¬ PenaltyRemittedByCanon1359 (c1359CaseForBatch007 .general .concealedInBadFaith) ⟨"B"⟩ :=
  canon1359_general_remission_excludes_maliciously_omitted_penalties _ _ (by decide) (by decide)

example : ¬ PenaltyRemittedByCanon1359
    { c1359CaseForBatch007 .general .notConcealedInBadFaith with petition := some ⟨"other"⟩ } ⟨"B"⟩ := by
  intro h
  rcases h.2.2.2.2 with particular | general
  · have wrong : RemissionScopeReviewByCanon1359.general = .particular := particular.1
    contradiction
  · have wrong : (some (⟨"other"⟩ : CanonLaw.Ontology.EventId)) = some ⟨"petition"⟩ := general.2.1.2.1
    contradiction

example : ¬ PenaltyRemittedByCanon1359 (c1359CaseForBatch007 .unreviewed .notConcealedInBadFaith) ⟨"B"⟩ := by
  intro h
  rcases h.2.2.2.2 with particular | general
  · have wrong : RemissionScopeReviewByCanon1359.unreviewed = .particular := particular.1
    contradiction
  · have wrong : RemissionScopeReviewByCanon1359.unreviewed = .general := general.1
    contradiction

example : ¬ PenaltyRemittedByCanon1359 (c1359CaseForBatch007 .general .notConcealedInBadFaith) ⟨"unheld"⟩ := by
  intro h
  rcases h.2.2.2.1.2.1 with a | b <;> contradiction

-- c.1360 historical: actual purported remission and same causal grave fear, no validity converse.
def c1360BaseForBatch007 : PurportedPenaltyRemissionByCanon1360 :=
  ⟨.physical ⟨"remitter"⟩,⟨"offender"⟩,⟨"penalty"⟩,⟨"remission"⟩,
    fun a o p r => a = .physical ⟨"remitter"⟩ ∧ o.key = "offender" ∧ p.key = "penalty" ∧ r.key = "remission"⟩

def c1360FearForBatch007 : GraveFearExtortionReviewByCanon1360 :=
  ⟨fun a pressure => a = .physical ⟨"remitter"⟩ ∧ pressure.key = "fear",
    fun a pressure r => a = .physical ⟨"remitter"⟩ ∧ pressure.key = "fear" ∧ r.key = "remission"⟩

def c1360OriginalForBatch007 : OriginalGraveFearRemissionByCanon1360 :=
  ⟨c1360BaseForBatch007,c1360FearForBatch007⟩

example : OriginalRemissionInvalidByCanon1360 c1360OriginalForBatch007 :=
  canon1360_1983_grave_fear_extortion_invalidates_remission _
    ⟨rfl,rfl,rfl,rfl⟩ ⟨⟨"fear"⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

example : ¬ OriginalRemissionInvalidByCanon1360
    { c1360OriginalForBatch007 with
      fearReview := { c1360FearForBatch007 with remissionActExtortedThrough := fun _ _ _ => False } } := by
  intro h
  rcases h.2 with ⟨_,_,noCause⟩
  exact noCause

example : ¬ OriginalRemissionInvalidByCanon1360
    { c1360OriginalForBatch007 with base := { c1360BaseForBatch007 with remissionAct := ⟨"other"⟩ } } := by
  intro h
  have wrong : ("other" : String) = "remission" := h.1.2.2.2
  contradiction

example : ¬ OriginalRemissionInvalidByCanon1360
    { c1360OriginalForBatch007 with
      fearReview := { c1360FearForBatch007 with graveFearExperiencedBy := fun _ _ => False } } := by
  intro h
  rcases h.2 with ⟨_,noGraveFear,_⟩
  exact noGraveFear

-- c.1360 revised: independent actual act-extortion alternatives. No judge or other ground required.
def c1360RevisedForBatch007 : RemissionCoercionByCanon1360 :=
  ⟨c1360BaseForBatch007,
    ⟨fun _ _ => False,fun _ _ _ => False⟩,
    fun a pressure => a = .physical ⟨"remitter"⟩ ∧ pressure.key = "force",
    fun a pressure => a = .physical ⟨"remitter"⟩ ∧ pressure.key = "fraud",
    fun a pressure r => a = .physical ⟨"remitter"⟩ ∧ (pressure.key = "force" ∨ pressure.key = "fraud") ∧ r.key = "remission"⟩

example : RemissionInvalidByCanon1360 c1360RevisedForBatch007 :=
  canon1360_force_extorted_remission_is_invalid _ ⟨rfl,rfl,rfl,rfl⟩
    ⟨⟨"force"⟩,⟨rfl,rfl⟩,⟨rfl,Or.inl rfl,rfl⟩⟩

example : RemissionInvalidByCanon1360
    { c1360RevisedForBatch007 with forceExertedAgainst := fun _ _ => False } :=
  canon1360_fraud_extorted_remission_is_invalid _ ⟨rfl,rfl,rfl,rfl⟩
    ⟨⟨"fraud"⟩,⟨rfl,rfl⟩,⟨rfl,Or.inr rfl,rfl⟩⟩

example : RemissionInvalidByCanon1360
    { c1360RevisedForBatch007 with
      fearReview := c1360FearForBatch007
      forceExertedAgainst := fun _ _ => False
      fraudPracticedAgainst := fun _ _ => False } :=
  canon1360_grave_fear_extorted_remission_is_invalid _ ⟨rfl,rfl,rfl,rfl⟩
    ⟨⟨"fear"⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

example : ¬ RemissionInvalidByCanon1360
    { c1360RevisedForBatch007 with remissionActExtortedThrough := fun _ _ _ => False } := by
  intro h
  rcases h.2 with ⟨_,_,cause⟩ | ⟨_,fear,_⟩ | ⟨_,_,cause⟩
  · exact cause
  · exact fear
  · exact cause

example : ¬ RemissionInvalidByCanon1360
    { c1360RevisedForBatch007 with base := { c1360BaseForBatch007 with remissionAct := ⟨"other"⟩ } } := by
  intro h
  have wrong : ("other" : String) = "remission" := h.1.2.2.2
  contradiction

-- c.1361 §1 original: independent additional modalities for same qualified proposed grant.
def c1361ProposedForBatch007 : ProposedPenaltyRemissionByCanon1361 :=
  ⟨⟨"recipient"⟩,⟨"penalty"⟩,⟨"remission"⟩,.physical ⟨"remitter"⟩,
    fun o p r => o.key = "recipient" ∧ p.key = "penalty" ∧ r.key = "remission",
    fun a o p r => a = .physical ⟨"remitter"⟩ ∧ o.key = "recipient" ∧ p.key = "penalty" ∧ r.key = "remission"⟩

def absent1361ForBatch007 : RecipientModeReviewByCanon1361p1 :=
  ⟨fun o r => o.key = "recipient" ∧ r.key = "remission",fun _ _ => False⟩

def conditional1361ForBatch007 : RecipientModeReviewByCanon1361p1 :=
  ⟨fun _ _ => False,fun r condition => r.key = "remission" ∧ condition.key = "condition"⟩

example : OriginalRecipientModePermittedByCanon1361p1 c1361ProposedForBatch007 absent1361ForBatch007 .absentPerson :=
  (canon1361p1_1983_absence_and_condition_are_independent_permissions
    c1361ProposedForBatch007 absent1361ForBatch007 ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩).1 ⟨rfl,rfl⟩

example : OriginalRecipientModePermittedByCanon1361p1 c1361ProposedForBatch007 conditional1361ForBatch007
    (.conditionalGrant ⟨"condition"⟩) :=
  (canon1361p1_1983_absence_and_condition_are_independent_permissions
    c1361ProposedForBatch007 conditional1361ForBatch007 ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩).2 _ ⟨rfl,rfl⟩

example : ¬ OriginalRecipientModePermittedByCanon1361p1
    { c1361ProposedForBatch007 with remitter := .physical ⟨"other"⟩ } absent1361ForBatch007 .absentPerson := by
  intro h
  have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"remitter"⟩ := h.1.2.1
  contradiction

example : ¬ OriginalRecipientModePermittedByCanon1361p1 c1361ProposedForBatch007 conditional1361ForBatch007
    (.conditionalGrant ⟨"other"⟩) := by
  intro h
  have wrong : ("other" : String) = "condition" := h.2.2
  contradiction

-- c.1361 §1 revised: absence alone and condition alone each independent.
example : RevisedRecipientModePermittedByCanon1361p1 c1361ProposedForBatch007 absent1361ForBatch007 .absentPerson :=
  canon1361p1_absent_recipient_is_independent_of_conditional_grant
    _ _ ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩

example : RevisedRecipientModePermittedByCanon1361p1 c1361ProposedForBatch007 conditional1361ForBatch007
    (.conditionalGrant ⟨"condition"⟩) :=
  canon1361p1_conditional_grant_is_independent_of_recipient_absence
    _ _ _ ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩

example : ¬ RevisedRecipientModePermittedByCanon1361p1
    { c1361ProposedForBatch007 with proposedRemission := ⟨"other"⟩ } absent1361ForBatch007 .absentPerson := by
  intro h
  have wrong : ("other" : String) = "remission" := h.2.2
  contradiction

example : ¬ RevisedRecipientModePermittedByCanon1361p1 c1361ProposedForBatch007 absent1361ForBatch007
    (.conditionalGrant ⟨"condition"⟩) :=
  fun h => h.2

-- c.1361 §2 original: exact external forum and writing duty or grave cause for selected form.
def c1361ExternalReviewForBatch007 (writing : RemissionWritingReviewByCanon1361p2)
    (cause : Prop) : ExternalRemissionFormReviewByCanon1361p2 :=
  ⟨⟨"form"⟩,fun r => if r.key = "remission" then .externalForum else .unreviewed,
    fun r f => if r.key = "remission" ∧ f.key = "form" then writing else .unreviewed,
    fun r f => r.key = "remission" ∧ f.key = "form" ∧ cause⟩

def no1361DisclosureForBatch007 : RemissionDisclosureReviewByCanon1361p3 :=
  ⟨.petition,⟨"petition"⟩,⟨"disclosure"⟩,⟨"excerpt"⟩,.physical ⟨"audience"⟩,
    fun _ _ _ => False,fun _ _ => False,fun _ _ _ _ => False,fun _ _ _ _ => False,fun _ _ _ _ => False⟩

def c1361OriginalFormForBatch007 (writing : RemissionWritingReviewByCanon1361p2)
    (cause : Prop) : OriginalRemissionFormByCanon1361 :=
  ⟨c1361ProposedForBatch007,c1361ExternalReviewForBatch007 writing cause,no1361DisclosureForBatch007⟩

example : OriginalExternalFormCompliesByCanon1361p2 (c1361OriginalFormForBatch007 .inWriting False) :=
  canon1361p2_1983_external_writing_establishes_form_condition _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ (by decide) (by decide)

example : OriginalExternalFormCompliesByCanon1361p2 (c1361OriginalFormForBatch007 .otherForm True) :=
  canon1361p2_1983_grave_cause_recommending_other_form_is_exception _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ (by decide) (by decide) ⟨rfl,rfl,True.intro⟩

example : ¬ OriginalExternalFormCompliesByCanon1361p2 (c1361OriginalFormForBatch007 .otherForm False) :=
  canon1361p2_1983_external_forum_needs_writing_or_grave_cause _
    ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,by decide,fun h => h.2.2⟩ (by decide)

example : ¬ OriginalExternalFormCompliesByCanon1361p2
    { c1361OriginalFormForBatch007 .otherForm True with formReview :=
      { c1361ExternalReviewForBatch007 .otherForm True with chosenForm := ⟨"other"⟩ } } := by
  intro h
  rcases h.2 with internal | external
  · have wrong : RemissionForumReviewByCanon1361p2.externalForum = .internalForum := internal
    contradiction
  · rcases external.2 with writing | other
    · have wrong : RemissionWritingReviewByCanon1361p2.unreviewed = .inWriting := writing
      contradiction
    · have wrong : RemissionWritingReviewByCanon1361p2.unreviewed = .otherForm := other.1
      contradiction

-- c.1361 §2 revised: same-form writing duty; explicit internal and unreviewed forum boundaries.
def no1361ReparationForBatch007 : PenaltyRemissionReparationCaseByCanon1361p4 :=
  ⟨⟨"delict"⟩,fun _ _ _ => False,
    ⟨.physical ⟨"ordinary"⟩,fun _ _ => False,fun _ _ _ _ => False,fun _ _ _ _ => False⟩⟩

def c1361RevisedFormForBatch007 (writing : RemissionWritingReviewByCanon1361p2)
    (cause : Prop) : RemissionFormByCanon1361 :=
  ⟨c1361ProposedForBatch007,c1361ExternalReviewForBatch007 writing cause,no1361DisclosureForBatch007,no1361ReparationForBatch007⟩

example : ExternalForumFormCompliesByCanon1361p2 (c1361RevisedFormForBatch007 .inWriting False) :=
  canon1361p2_external_writing_establishes_form_condition _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ (by decide) (by decide)

example : ExternalForumFormCompliesByCanon1361p2 (c1361RevisedFormForBatch007 .otherForm True) :=
  canon1361p2_grave_cause_recommending_other_form_is_exception _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ (by decide) (by decide) ⟨rfl,rfl,True.intro⟩

example : ¬ ExternalForumFormCompliesByCanon1361p2 (c1361RevisedFormForBatch007 .otherForm False) :=
  canon1361p2_external_forum_remission_requires_writing_without_grave_cause _
    ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,by decide,fun h => h.2.2⟩ (by decide)

example : ExternalForumFormCompliesByCanon1361p2
    { c1361RevisedFormForBatch007 .unreviewed False with formReview :=
      { c1361ExternalReviewForBatch007 .unreviewed False with forumReview := fun _ => .internalForum } } :=
  ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,Or.inl rfl⟩

example : ¬ ExternalForumFormCompliesByCanon1361p2
    { c1361RevisedFormForBatch007 .inWriting True with formReview :=
      { c1361ExternalReviewForBatch007 .inWriting True with forumReview := fun _ => .unreviewed } } := by
  intro h
  rcases h.2 with internal | external
  · have wrong : RemissionForumReviewByCanon1361p2.unreviewed = .internalForum := internal
    contradiction
  · have wrong : RemissionForumReviewByCanon1361p2.unreviewed = .externalForum := external.1
    contradiction

-- c.1361 §3 original: petition and actual remission distinct, scope-limited exceptions.
def c1361DisclosureForBatch007 : RemissionDisclosureReviewByCanon1361p3 :=
  ⟨.petition,⟨"petition"⟩,⟨"disclosure"⟩,⟨"excerpt"⟩,.physical ⟨"audience"⟩,
    fun o matter r => o.key = "recipient" ∧ matter.key = "petition" ∧ r.key = "remission",
    fun o matter => o.key = "recipient" ∧ matter.key = "remission",
    fun d m e a => d.key = "disclosure" ∧ m.key = "petition" ∧ e.key = "excerpt" ∧ a = .physical ⟨"audience"⟩,
    fun o m e a => o.key = "recipient" ∧ m.key = "petition" ∧ e.key = "excerpt" ∧ a = .physical ⟨"audience"⟩,
    fun _ _ _ _ => False⟩

def c1361OriginalDisclosureForBatch007 : OriginalRemissionFormByCanon1361 :=
  { c1361OriginalFormForBatch007 .inWriting False with disclosureReview := c1361DisclosureForBatch007 }

example : OriginalDisclosurePermittedByCanon1361p3 c1361OriginalDisclosureForBatch007 :=
  canon1361p3_1983_covered_matter_disclosure_allowed_with_qualified_exception _
    ⟨rfl,rfl,rfl⟩ (Or.inl ⟨rfl,rfl,rfl,rfl⟩)

example : ¬ OriginalDisclosurePermittedByCanon1361p3
    { c1361OriginalDisclosureForBatch007 with disclosureReview :=
      { c1361DisclosureForBatch007 with disclosedExtent := ⟨"full"⟩ } } := by
  intro h
  rcases h.2 with reputation | scandal
  · have wrong : ("full" : String) = "excerpt" := reputation.2.2.1
    contradiction
  · exact scandal

example : ¬ OriginalDisclosurePermittedByCanon1361p3
    { c1361OriginalDisclosureForBatch007 with disclosureReview :=
      { c1361DisclosureForBatch007 with matterKind := .remission, matter := ⟨"remission"⟩ } } := by
  intro h
  rcases h.2 with reputation | scandal
  · have wrong : ("remission" : String) = "petition" := reputation.2.1
    contradiction
  · exact scandal

def c1361OriginalNoExceptionForBatch007 : OriginalRemissionFormByCanon1361 :=
  { c1361OriginalDisclosureForBatch007 with disclosureReview :=
    { c1361DisclosureForBatch007 with usefulForOffenderReputation := fun _ _ _ _ => False } }

example : ¬ OriginalConfidentialityCompliedWithByCanon1361p3 c1361OriginalNoExceptionForBatch007 :=
  canon1361p3_1983_covered_actual_disclosure_without_exception_fails_confidentiality _
    ⟨⟨rfl,rfl,rfl⟩,fun h => h.elim id id⟩ ⟨rfl,rfl,rfl,rfl⟩

example : OriginalConfidentialityCompliedWithByCanon1361p3
    { c1361OriginalNoExceptionForBatch007 with disclosureReview :=
      { c1361OriginalNoExceptionForBatch007.disclosureReview with actualDisclosureOfMatterToAudience := fun _ _ _ _ => False } } :=
  ⟨⟨rfl,rfl,rfl⟩,Or.inl id⟩

-- c.1361 §3 revised: independent necessary scandal-repair extent for actual remission.
def c1361ScandalRemissionForBatch007 : RemissionDisclosureReviewByCanon1361p3 :=
  { c1361DisclosureForBatch007 with
    matterKind := .remission
    matter := ⟨"remission"⟩
    usefulForOffenderReputation := fun _ _ _ _ => False
    necessaryForScandalRepair := fun o m e a => o.key = "recipient" ∧ m.key = "remission" ∧
      e.key = "excerpt" ∧ a = .physical ⟨"audience"⟩ }

def c1361RevisedDisclosureForBatch007 : RemissionFormByCanon1361 :=
  { c1361RevisedFormForBatch007 .inWriting False with disclosureReview := c1361ScandalRemissionForBatch007 }

example : DisclosureAllowedByCanon1361p3 c1361RevisedDisclosureForBatch007 :=
  canon1361p3_covered_matter_disclosure_allowed_with_qualified_exception _
    ⟨rfl,⟨rfl,rfl⟩⟩ (Or.inr ⟨rfl,rfl,rfl,rfl⟩)

example : ¬ DisclosureAllowedByCanon1361p3
    { c1361RevisedDisclosureForBatch007 with disclosureReview :=
      { c1361ScandalRemissionForBatch007 with audience := .physical ⟨"other"⟩ } } := by
  intro h
  rcases h.2 with reputation | scandal
  · exact reputation
  · have wrong : CanonLaw.Ontology.SubjectId.physical ⟨"other"⟩ = .physical ⟨"audience"⟩ := scandal.2.2.2
    contradiction

example : ¬ DisclosureAllowedByCanon1361p3
    { c1361RevisedDisclosureForBatch007 with disclosureReview :=
      { c1361ScandalRemissionForBatch007 with actualRemissionAct := fun _ _ => False } } :=
  fun h => h.1.2

example : ¬ ConfidentialityCompliedWithByCanon1361p3
    { c1361RevisedDisclosureForBatch007 with disclosureReview :=
      { c1361DisclosureForBatch007 with usefulForOffenderReputation := fun _ _ _ _ => False } } :=
  canon1361p3_covered_actual_disclosure_without_exception_fails_confidentiality _
    ⟨⟨rfl,rfl,rfl⟩,fun h => h.elim id id⟩ ⟨rfl,rfl,rfl,rfl⟩

-- c.1361 §4 revised: actual no harm or prudent same-case judgment, conditional Guide possibility.
def c1361ReparationForBatch007 : PenaltyRemissionReparationCaseByCanon1361p4 :=
  ⟨⟨"delict"⟩,fun o d p => o.key = "recipient" ∧ d.key = "delict" ∧ p.key = "penalty",
    ⟨.physical ⟨"ordinary"⟩,fun _ _ => False,
      fun a o d r => a = .physical ⟨"ordinary"⟩ ∧ o.key = "recipient" ∧ d.key = "delict" ∧ r.key = "remission",
      fun a o d r => a = .physical ⟨"ordinary"⟩ ∧ o.key = "recipient" ∧ d.key = "delict" ∧ r.key = "remission"⟩⟩

def c1361RepairedForBatch007 : RemissionFormByCanon1361 :=
  { c1361RevisedFormForBatch007 .inWriting False with reparation := c1361ReparationForBatch007 }

example : ReparationConditionForRemissionByCanon1361p4 c1361RepairedForBatch007 :=
  canon1361p4_reparation_condition_when_no_harm_or_prudently_judged_repaired _
    ⟨rfl,rfl,rfl⟩ (Or.inr ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩)

example : RemissionMayBeGivenByCanon1361 c1361RepairedForBatch007 :=
  ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,
    canon1361p2_external_writing_establishes_form_condition _
      ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ (by decide) (by decide),
    ⟨⟨rfl,rfl,rfl⟩,Or.inr ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩⟩

example : ¬ ReparationConditionForRemissionByCanon1361p4
    { c1361RepairedForBatch007 with reparation := { c1361ReparationForBatch007 with delict := ⟨"other"⟩ } } := by
  intro h
  have wrong : ("other" : String) = "delict" := h.1.2.1
  contradiction

def c1361UnrepairedForBatch007 : RemissionFormByCanon1361 :=
  { c1361RepairedForBatch007 with reparation :=
    { c1361ReparationForBatch007 with review :=
      { c1361ReparationForBatch007.review with harmRepairedInPrudentJudgment := fun _ _ _ _ => False } } }

example : ¬ RemissionMayBeGivenByCanon1361 c1361UnrepairedForBatch007 :=
  canon1361p4_unrepaired_damage_blocks_remission _ id id

def c1361GuideForBatch007 : GuideEarlyReparationReviewByCanon1361p4 :=
  ⟨fun o d => o.key = "recipient" ∧ d.key = "delict",fun _ _ _ => True,fun _ _ _ => True,fun _ _ _ => True⟩

example : PossibleEarlyRemissionUnderGuideByCanon1361p4 c1361UnrepairedForBatch007 c1361GuideForBatch007 ∧
    ¬ RemissionMayBeGivenByCanon1361 c1361UnrepairedForBatch007 :=
  ⟨⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl,rfl⟩,
      ⟨rfl,rfl⟩,True.intro,True.intro,True.intro⟩,
    canon1361p4_unrepaired_damage_blocks_remission _ id id⟩

example : ¬ PossibleEarlyRemissionUnderGuideByCanon1361p4 c1361UnrepairedForBatch007
    { c1361GuideForBatch007 with ordinaryReasonablyTrustsRepairCommitment := fun _ _ _ => False } :=
  fun h => h.2.2.2.2.2.2.1

-- c.1361 §4: exact listed compulsion candidates, before or after actual censure remission.
def c1361CompulsionForBatch007 (kind : ExpiatoryPenaltyKindByCanon1336) : ReparationCompulsionCaseByCanon1361p4 :=
  ⟨c1361UnrepairedForBatch007,.physical ⟨"ordinary"⟩,⟨"candidate"⟩,⟨kind,.fixedTerm⟩,
    fun o d => o.key = "recipient" ∧ d.key = "delict",
    fun a o d p => a = .physical ⟨"ordinary"⟩ ∧ o.key = "recipient" ∧ d.key = "delict" ∧ p.key = "candidate",
    fun a o d p _ => a = .physical ⟨"ordinary"⟩ ∧ o.key = "recipient" ∧ d.key = "delict" ∧ p.key = "candidate",
    fun o p r => o.key = "recipient" ∧ p.key = "penalty" ∧ r.key = "remission"⟩

example : ReparationMayBeCompelledByCanon1361p4 (c1361CompulsionForBatch007 .ecclesiasticalFine) :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,Or.inl rfl,⟨rfl,rfl,rfl,rfl⟩⟩

example : ReparationMayBeCompelledAfterCensureRemissionByCanon1361p4 (c1361CompulsionForBatch007 .prohibitResidence) :=
  canon1361p4_reparation_can_be_compelled_even_after_censure_is_remitted _
    ⟨rfl,rfl,rfl⟩ ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,Or.inr (Or.inl rfl),⟨rfl,rfl,rfl,rfl⟩⟩

example : ReparationMayBeCompelledByCanon1361p4 (c1361CompulsionForBatch007 .depriveOfficeOrFunction) :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,Or.inr (Or.inr rfl),⟨rfl,rfl,rfl,rfl⟩⟩

example : ¬ ReparationMayBeCompelledByCanon1361p4 (c1361CompulsionForBatch007 .dismissFromClericalState) :=
  canon1361p4_dismissal_not_in_referenced_paragraphs _ rfl

example : ¬ ReparationMayBeCompelledByCanon1361p4
    { c1361CompulsionForBatch007 .ecclesiasticalFine with proposedPenalty := ⟨"other"⟩ } := by
  intro h
  have wrong : ("other" : String) = "candidate" := h.2.2.1.2.2.2
  contradiction

example : ¬ ReparationMayBeCompelledByCanon1361p4
    { c1361CompulsionForBatch007 .ecclesiasticalFine with actualReparationOrRestitutionStillDue := fun _ _ => False } :=
  fun h => h.2.1

-- c.1362 §1 original: actual same action and qualified three-year term completion.
def c1362CriminalActionForBatch007 : CriminalActionPrescriptionCaseByCanon1362 :=
  ⟨⟨"offender"⟩,⟨"delict"⟩,⟨"criminal action"⟩,
    fun o d a => o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action"⟩

def c1362CompletionForBatch007 (evaluation : Nat) : PrescriptionCompletionReviewByCanon1362 :=
  ⟨⟨10⟩,⟨100⟩,⟨evaluation⟩,fun o d a t start finish =>
    o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action" ∧
    t = generalThreeYearTermByCanon1362 ∧ start.tick = 10 ∧ finish.tick = 100⟩

def noParticular1362ForBatch007 : ParticularPrescriptionTermReviewByCanon1362p1i3 :=
  ⟨fun _ _ => False,fun _ _ _ => False,fun _ _ _ => False,fun _ _ => False⟩

def commission1362StartForBatch007 : PrescriptionStartDayReviewByCanon1362p2 :=
  ⟨⟨2030,1,1⟩,fun _ _ => .completedNoncontinuing,
    fun o d day => o.key = "offender" ∧ d.key = "delict" ∧ day.year = 2030 ∧ day.month = 1 ∧ day.day = 1,
    fun _ _ _ => False,
    fun o d day instant => o.key = "offender" ∧ d.key = "delict" ∧ day.year = 2030 ∧ day.month = 1 ∧
      day.day = 1 ∧ instant.tick = 10⟩

def original1362GeneralForBatch007 (evaluation : Nat) : OriginalGeneralPrescriptionCaseByCanon1362p1 :=
  ⟨c1362CriminalActionForBatch007,c1362CompletionForBatch007 evaluation,commission1362StartForBatch007,fun _ _ _ => .doesNotApply,fun _ _ _ => False,noParticular1362ForBatch007⟩

example : OriginalGeneralCriminalActionExtinguishedByCanon1362p1 (original1362GeneralForBatch007 100) :=
  canon1362p1_1983_general_action_has_three_year_term _
    ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,(fun h => h.elim (fun _ no => no)),fun h => h.elim (fun _ no => no.1)⟩ ⟨⟨⟨rfl,rfl,rfl⟩,Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide⟩⟩

example : ¬ OriginalGeneralCriminalActionExtinguishedByCanon1362p1 (original1362GeneralForBatch007 99) := by
  intro h
  have early : 100 ≤ 99  := h.2.2.2.2
  omega

example : ¬ OriginalGeneralPrescriptionRouteByCanon1362p1
    { original1362GeneralForBatch007 100 with exceptionReview := fun _ _ exception =>
      if exception = .reservedToCongregationForDoctrineOfFaith then .applies else .doesNotApply } :=
  canon1362p1_1983_any_applicable_exception_excludes_general_route _ .reservedToCongregationForDoctrineOfFaith (by decide)

example : ¬ OriginalGeneralPrescriptionRouteByCanon1362p1
    { original1362GeneralForBatch007 100 with exceptionReview := fun _ _ _ => .unreviewed } := by
  intro h
  have wrong : PrescriptionExceptionReviewStatusByCanon1362.unreviewed = .doesNotApply := h.2.1
  contradiction

example : ¬ OriginalGeneralCriminalActionExtinguishedByCanon1362p1
    { original1362GeneralForBatch007 100 with base := { c1362CriminalActionForBatch007 with delict := ⟨"other"⟩ } } := by
  intro h
  have wrong : ("other" : String) = "delict" := h.2.1.1.2.1
  contradiction

-- c.1362 §1 revised: exact three-year endpoint and independently reviewed exception scopes.
def noContrary1362StartForBatch007 : RevisedContraryStartRuleReviewByCanon1362p2 :=
  ⟨fun _ _ _ => True,fun _ _ _ _ => False,fun _ _ _ _ => False,fun _ _ _ _ _ => False⟩

def noSuspension1362ClockForBatch007 : RevisedPrescriptionClockReviewByCanon1362p3 :=
  ⟨fun _ => False,fun _ _ _ _ _ => True,fun _ => False,
    fun o d a _ t now count finish => o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action" ∧
      count = now.tick - t.tick ∧ finish.tick = 100⟩

def revised1362GeneralForBatch007 (evaluation : Nat) : RevisedGeneralPrescriptionCaseByCanon1362p1 :=
  ⟨c1362CriminalActionForBatch007,c1362CompletionForBatch007 evaluation,commission1362StartForBatch007,noContrary1362StartForBatch007,noSuspension1362ClockForBatch007,fun _ _ _ => .doesNotApply,fun _ _ _ => False,noParticular1362ForBatch007⟩

example : RevisedGeneralCriminalActionExtinguishedByCanon1362p1 (revised1362GeneralForBatch007 100) :=
  canon1362p1_general_action_period_is_three_years _
    ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,(fun h => h.elim (fun _ no => no)),fun h => h.elim (fun _ no => no.1)⟩ ⟨⟨⟨rfl,rfl,rfl⟩,Or.inl ⟨⟨True.intro,fun h => h.elim (fun _ no => no.1)⟩,Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨⟨by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide⟩,
      ⟨90,Or.inl ⟨True.intro,(fun h => h.elim (fun _ known => known.1)),by decide,rfl⟩,
        ⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩⟩

example : ¬ RevisedGeneralCriminalActionExtinguishedByCanon1362p1 (revised1362GeneralForBatch007 99) := by
  intro h
  have early : 100 ≤ 99 := h.2.2.1.2.2
  omega

example : ¬ RevisedGeneralPrescriptionRouteByCanon1362p1
    { revised1362GeneralForBatch007 100 with exceptionReview := fun _ _ exception =>
      if exception = .listedOffense then .applies else .doesNotApply } :=
  canon1362p1_any_applicable_revised_exception_excludes_general_route _ .listedOffense (by decide)

example : ¬ RevisedGeneralPrescriptionRouteByCanon1362p1
    { revised1362GeneralForBatch007 100 with exceptionReview := fun _ _ _ => .unreviewed } := by
  intro h
  have wrong : PrescriptionExceptionReviewStatusByCanon1362.unreviewed = .doesNotApply := h.2.2.1
  contradiction

example : ¬ RevisedGeneralCriminalActionExtinguishedByCanon1362p1
    { revised1362GeneralForBatch007 100 with timeReview :=
      { c1362CompletionForBatch007 100 with completion := ⟨99⟩ } } := by
  intro h
  have wrong : (99 : Nat) = 100 := h.2.2.1.2.1.2.2.2.2.2
  contradiction

-- c.1362 §1 n.1 original: reviewed actual reservation excludes general term.
def originalReserved1362ForBatch007 : OriginalGeneralPrescriptionCaseByCanon1362p1 :=
  { original1362GeneralForBatch007 100 with exceptionReview := fun a d exception =>
      if a.key = "criminal action" ∧ d.key = "delict" ∧ exception = .reservedToCongregationForDoctrineOfFaith
      then .applies else .unreviewed }

example : OriginalReservedActionByCanon1362p1i1 originalReserved1362ForBatch007 :=
  ⟨⟨rfl,rfl,rfl⟩,by decide⟩

example : ¬ OriginalGeneralPrescriptionRouteByCanon1362p1 originalReserved1362ForBatch007 :=
  canon1362p1i1_1983_reserved_offense_not_assigned_general_term _ ⟨⟨rfl,rfl,rfl⟩,by decide⟩

example : ¬ OriginalReservedActionByCanon1362p1i1
    { originalReserved1362ForBatch007 with base := { c1362CriminalActionForBatch007 with delict := ⟨"other"⟩ } } := by
  intro h
  have wrong : ("other" : String) = "delict" := h.1.2.1
  contradiction

example : ¬ OriginalReservedActionByCanon1362p1i1
    { originalReserved1362ForBatch007 with exceptionReview := fun _ _ _ => .unreviewed } := by
  intro h
  have wrong : PrescriptionExceptionReviewStatusByCanon1362.unreviewed = .applies := h.2
  contradiction

-- c.1362 §1 n.1 revised: scoped actual reserved action and separate special-norm requirement.
def revisedReserved1362ForBatch007 : RevisedGeneralPrescriptionCaseByCanon1362p1 :=
  { revised1362GeneralForBatch007 100 with exceptionReview := fun a d exception =>
      if a.key = "criminal action" ∧ d.key = "delict" ∧ exception = .reservedToCongregationForDoctrineOfFaith
      then .applies else .unreviewed }

example : RevisedSpecialNormsRequiredByCanon1362p1i1 revisedReserved1362ForBatch007 ∧
    ¬ RevisedGeneralPrescriptionRouteByCanon1362p1 revisedReserved1362ForBatch007 :=
  canon1362p1_reserved_faith_offense_uses_special_norms_not_general_period _ ⟨⟨rfl,rfl,rfl⟩,by decide⟩

example : ¬ RevisedSpecialNormsRequiredByCanon1362p1i1
    { revisedReserved1362ForBatch007 with base := { c1362CriminalActionForBatch007 with criminalAction := ⟨"other"⟩ } } := by
  intro h
  cases h with
  | reserved actual =>
    have wrong : ("other" : String) = "criminal action" := actual.1.2.2
    contradiction

example : ¬ RevisedSpecialNormsRequiredByCanon1362p1i1
    { revisedReserved1362ForBatch007 with exceptionReview := fun _ _ _ => .unreviewed } := by
  intro h
  cases h with
  | reserved actual =>
    have wrong : PrescriptionExceptionReviewStatusByCanon1362.unreviewed = .applies := actual.2
    contradiction

-- c.1362 §1 n.2 original: exact four historical references and actual five-year term expiry.
def originalListed1362ForBatch007 (evaluation : Nat) (offense : OriginalFiveYearOffenseByCanon1362p1i2) :
    OriginalGeneralPrescriptionCaseByCanon1362p1 :=
  { original1362GeneralForBatch007 evaluation with
    originalListedOffenseEstablished := fun o d ref => o.key = "offender" ∧ d.key = "delict" ∧ ref = offense
    timeReview := { c1362CompletionForBatch007 evaluation with
      reviewedTermCompletion := fun o d a t start finish => o.key = "offender" ∧ d.key = "delict" ∧
        a.key = "criminal action" ∧ t = ⟨.year,5⟩ ∧ start.tick = 10 ∧ finish.tick = 100 } }

example (offense : OriginalFiveYearOffenseByCanon1362p1i2) :
    OriginalListedFiveYearRouteByCanon1362p1i2 (originalListed1362ForBatch007 100 offense) :=
  canon1362p1i2_1983_four_listed_canons_have_five_year_term _ ⟨rfl,rfl,rfl⟩ offense ⟨rfl,rfl,rfl⟩

example : OriginalListedFiveYearCriminalActionExtinguishedByCanon1362p1i2
    (originalListed1362ForBatch007 100 .canon1394) :=
  canon1362p1i2_1983_nonreserved_listed_action_extinguished_after_five_year_term _
    ⟨⟨rfl,rfl,rfl⟩,⟨.canon1394,rfl,rfl,rfl⟩⟩ rfl ⟨⟨⟨rfl,rfl,rfl⟩,Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide⟩⟩

example : ¬ OriginalListedFiveYearCriminalActionExtinguishedByCanon1362p1i2
    (originalListed1362ForBatch007 99 .canon1398) := by
  intro h
  have early : 100 ≤ 99  := h.2.2.2.2.2
  omega

example : ¬ OriginalGeneralPrescriptionRouteByCanon1362p1 (originalListed1362ForBatch007 100 .canon1395) :=
  canon1362p1i2_1983_actual_listed_offense_excludes_general_even_if_label_inconsistent _
    ⟨⟨rfl,rfl,rfl⟩,⟨.canon1395,rfl,rfl,rfl⟩⟩

example : ¬ OriginalListedFiveYearRouteByCanon1362p1i2 (original1362GeneralForBatch007 100) := by
  intro h
  rcases h.2 with ⟨_,classified⟩
  exact classified

example : ¬ OriginalListedFiveYearCriminalActionExtinguishedByCanon1362p1i2
    { originalListed1362ForBatch007 100 .canon1397 with exceptionReview := fun _ _ _ => .applies } := by
  intro h
  have wrong : PrescriptionExceptionReviewStatusByCanon1362.applies = .doesNotApply := h.2.1
  contradiction

-- c.1362 §1 n.2 revised: exact listed references and c.1398 distinction.
example : RevisedListedTermByCanon1362p1i2 .canon1376 = ⟨.year,7⟩ := rfl
example : RevisedListedTermByCanon1362p1i2 .canon1377 = ⟨.year,7⟩ := rfl
example : RevisedListedTermByCanon1362p1i2 .canon1378 = ⟨.year,7⟩ := rfl
example : RevisedListedTermByCanon1362p1i2 .canon1393p1 = ⟨.year,7⟩ := rfl
example : RevisedListedTermByCanon1362p1i2 .canon1394 = ⟨.year,7⟩ := rfl
example : RevisedListedTermByCanon1362p1i2 .canon1395 = ⟨.year,7⟩ := rfl
example : RevisedListedTermByCanon1362p1i2 .canon1397 = ⟨.year,7⟩ := rfl
example : RevisedListedTermByCanon1362p1i2 .canon1398p2 = ⟨.year,7⟩ := rfl
example : RevisedListedTermByCanon1362p1i2 .canon1398p1 = ⟨.year,20⟩ := rfl

def revisedListed1362ForBatch007 (evaluation : Nat) (offense : RevisedListedOffenseByCanon1362p1i2) :
    RevisedGeneralPrescriptionCaseByCanon1362p1 :=
  { revised1362GeneralForBatch007 evaluation with
    revisedListedOffenseEstablished := fun o d ref => o.key = "offender" ∧ d.key = "delict" ∧ ref = offense
    timeReview := { c1362CompletionForBatch007 evaluation with
      reviewedTermCompletion := fun o d a t start finish => o.key = "offender" ∧ d.key = "delict" ∧
        a.key = "criminal action" ∧ t = RevisedListedTermByCanon1362p1i2 offense ∧ start.tick = 10 ∧ finish.tick = 100 } }

theorem revisedListedRouteForBatch007 (evaluation : Nat) (offense : RevisedListedOffenseByCanon1362p1i2) :
    RevisedListedTermRouteByCanon1362p1i2 (revisedListed1362ForBatch007 evaluation offense)
      (RevisedListedTermByCanon1362p1i2 offense) :=
  ⟨⟨⟨rfl,rfl,rfl⟩,⟨offense,rfl,rfl,rfl⟩⟩,rfl,
    fun _ classified => congrArg RevisedListedTermByCanon1362p1i2 classified.2.2⟩

example : RevisedListedCriminalActionExtinguishedByCanon1362p1i2
    (revisedListed1362ForBatch007 100 .canon1398p2) ⟨.year,7⟩ :=
  canon1362p1_enumerated_action_period_is_seven_years _ (revisedListedRouteForBatch007 _ _)
    ⟨⟨⟨rfl,rfl,rfl⟩,Or.inl ⟨⟨True.intro,fun h => h.elim (fun _ no => no.1)⟩,Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨⟨by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide⟩,
      ⟨90,Or.inl ⟨True.intro,(fun h => h.elim (fun _ known => known.1)),by decide,rfl⟩,
        ⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩⟩

example : RevisedListedCriminalActionExtinguishedByCanon1362p1i2
    (revisedListed1362ForBatch007 100 .canon1398p1) ⟨.year,20⟩ :=
  canon1362p1_canon1398p1_action_period_is_twenty_years _ (revisedListedRouteForBatch007 _ _)
    ⟨⟨⟨rfl,rfl,rfl⟩,Or.inl ⟨⟨True.intro,fun h => h.elim (fun _ no => no.1)⟩,Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨⟨by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide⟩,
      ⟨90,Or.inl ⟨True.intro,(fun h => h.elim (fun _ known => known.1)),by decide,rfl⟩,
        ⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩⟩

example : ¬ RevisedListedTermRouteByCanon1362p1i2 (revisedListed1362ForBatch007 100 .canon1398p1) ⟨.year,7⟩ := by
  intro h
  have wrong : (⟨.year,20⟩ : PrescriptionTermByCanon1362) = ⟨.year,7⟩ :=
    h.2.2 .canon1398p1 ⟨rfl,rfl,rfl⟩
  contradiction

example : ¬ RevisedListedCriminalActionExtinguishedByCanon1362p1i2
    (revisedListed1362ForBatch007 99 .canon1398p1) ⟨.year,20⟩ := by
  intro h
  have early : 100 ≤ 99 := h.2.2.1.2.2
  omega

example : ¬ RevisedListedTermRouteByCanon1362p1i2
    { revisedListed1362ForBatch007 100 .canon1398p1 with exceptionReview := fun _ _ _ => .applies } ⟨.year,20⟩ := by
  intro h
  have wrong : PrescriptionExceptionReviewStatusByCanon1362.applies = .doesNotApply := h.2.1
  contradiction

example : ¬ RevisedGeneralPrescriptionRouteByCanon1362p1 (revisedListed1362ForBatch007 100 .canon1393p1) :=
  canon1362p1i2_actual_listed_offense_excludes_general_even_if_label_inconsistent _
    ⟨⟨rfl,rfl,rfl⟩,⟨.canon1393p1,rfl,rfl,rfl⟩⟩

example (term : PrescriptionTermByCanon1362) : ¬ RevisedListedTermRouteByCanon1362p1i2
    { revisedListed1362ForBatch007 100 .canon1398p1 with revisedListedOffenseEstablished := fun _ _ ref =>
      ref = .canon1398p1 ∨ ref = .canon1398p2 } term := by
  intro h
  have twenty := h.2.2 .canon1398p1 (Or.inl rfl)
  have seven := h.2.2 .canon1398p2 (Or.inr rfl)
  have wrong : (⟨.year,20⟩ : PrescriptionTermByCanon1362) = ⟨.year,7⟩ := twenty.trans seven.symm
  contradiction

-- c.1362 §1 n.3 original: actual other term established by applicable particular law.
def particular1362ReviewForBatch007 : ParticularPrescriptionTermReviewByCanon1362p1i3 :=
  ⟨fun o d => o.key = "offender" ∧ d.key = "delict",
    fun l o d => l.key = "particular law" ∧ o.key = "offender" ∧ d.key = "delict",
    fun l d t => l.key = "particular law" ∧ d.key = "delict" ∧ t = ⟨.month,18⟩,
    fun l t => l.key = "particular law" ∧ t = ⟨.month,18⟩⟩

def originalParticular1362ForBatch007 (evaluation : Nat) : OriginalGeneralPrescriptionCaseByCanon1362p1 :=
  { original1362GeneralForBatch007 evaluation with
    particularTermReview := particular1362ReviewForBatch007
    timeReview := { c1362CompletionForBatch007 evaluation with reviewedTermCompletion := fun o d a t start finish =>
      o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action" ∧
        t = ⟨.month,18⟩ ∧ start.tick = 10 ∧ finish.tick = 100 } }

theorem originalParticularRouteForBatch007 (evaluation : Nat) :
    OriginalParticularTermRouteByCanon1362p1i3 (originalParticular1362ForBatch007 evaluation) ⟨.month,18⟩ :=
  canon1362p1i3_1983_particular_law_supplies_its_own_term _ _ ⟨rfl,rfl,rfl⟩
    ⟨⟨rfl,rfl⟩,⟨⟨⟨⟨⟨"local code"⟩,1⟩,none,none⟩,"particular law"⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    (fun _ established => by rcases established.2 with ⟨law,applicable,set,different⟩; exact set.2.2)

example : OriginalParticularTermCriminalActionExtinguishedByCanon1362p1i3
    (originalParticular1362ForBatch007 100) ⟨.month,18⟩ :=
  canon1362p1i3_1983_nonreserved_action_extinguished_after_particular_term _ _
    (originalParticularRouteForBatch007 _) rfl ⟨⟨⟨rfl,rfl,rfl⟩,Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide⟩⟩

example : ¬ OriginalParticularTermCriminalActionExtinguishedByCanon1362p1i3
    (originalParticular1362ForBatch007 99) ⟨.month,18⟩ := by
  intro h
  have early : 100 ≤ 99  := h.2.2.2.2.2
  omega

example : ¬ OriginalGeneralPrescriptionRouteByCanon1362p1 (originalParticular1362ForBatch007 100) :=
  canon1362p1i3_1983_actual_particular_term_excludes_general_even_if_label_inconsistent _ _
    (originalParticularRouteForBatch007 100).2.1

example : ¬ OriginalParticularTermRouteByCanon1362p1i3
    { originalParticular1362ForBatch007 100 with particularTermReview :=
      { particular1362ReviewForBatch007 with reviewedNotPunishedByCommonLaw := fun _ _ => False } } ⟨.month,18⟩ :=
  fun h => h.2.1.1

example : ¬ OriginalParticularTermRouteByCanon1362p1i3
    { originalParticular1362ForBatch007 100 with particularTermReview :=
      { particular1362ReviewForBatch007 with reviewedTermDiffersFromGeneralThreeYears := fun _ _ => False } } ⟨.month,18⟩ := by
  intro h
  rcases h.2.1.2 with ⟨_,_,_,noDifference⟩
  exact noDifference

-- c.1362 §1 n.3 revised: particular law may specify a different non-year term.
def revisedParticularReviewForBatch007 : ParticularPrescriptionTermReviewByCanon1362p1i3 :=
  { particular1362ReviewForBatch007 with
    termEstablishedByParticularLaw := fun l d t => l.key = "particular law" ∧ d.key = "delict" ∧ t = ⟨.day,90⟩
    reviewedTermDiffersFromGeneralThreeYears := fun l t => l.key = "particular law" ∧ t = ⟨.day,90⟩ }

def revisedParticular1362ForBatch007 (evaluation : Nat) : RevisedGeneralPrescriptionCaseByCanon1362p1 :=
  { revised1362GeneralForBatch007 evaluation with
    particularTermReview := revisedParticularReviewForBatch007
    timeReview := { c1362CompletionForBatch007 evaluation with reviewedTermCompletion := fun o d a t start finish =>
      o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action" ∧
        t = ⟨.day,90⟩ ∧ start.tick = 10 ∧ finish.tick = 100 } }

theorem revisedParticularRouteForBatch007 (evaluation : Nat) :
    RevisedParticularTermRouteByCanon1362p1i3 (revisedParticular1362ForBatch007 evaluation) ⟨.day,90⟩ :=
  canon1362p1_particular_law_period_is_preserved_as_an_explicit_parameter _ _ ⟨rfl,rfl,rfl⟩
    ⟨⟨rfl,rfl⟩,⟨⟨⟨⟨⟨"local code"⟩,1⟩,none,none⟩,"particular law"⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    (fun _ established => by rcases established.2 with ⟨law,applicable,set,different⟩; exact set.2.2)

example : RevisedParticularTermCriminalActionExtinguishedByCanon1362p1i3
    (revisedParticular1362ForBatch007 100) ⟨.day,90⟩ :=
  canon1362p1i3_nonreserved_action_extinguished_after_particular_term _ _
    (revisedParticularRouteForBatch007 _) rfl ⟨⟨⟨rfl,rfl,rfl⟩,Or.inl ⟨⟨True.intro,fun h => h.elim (fun _ no => no.1)⟩,Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,⟨⟨by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide⟩,
      ⟨90,Or.inl ⟨True.intro,(fun h => h.elim (fun _ known => known.1)),by decide,rfl⟩,
        ⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩⟩

example : ¬ RevisedGeneralPrescriptionRouteByCanon1362p1 (revisedParticular1362ForBatch007 100) :=
  canon1362p1i3_actual_particular_term_excludes_general_even_if_label_inconsistent _ _
    (revisedParticularRouteForBatch007 100).2.1

example : ¬ RevisedParticularTermRouteByCanon1362p1i3
    { revisedParticular1362ForBatch007 100 with particularTermReview :=
      { revisedParticularReviewForBatch007 with applicableParticularLawForDelict := fun _ _ _ => False } } ⟨.day,90⟩ := by
  intro h
  rcases h.2.1.2 with ⟨_,noApplicability,_,_⟩
  exact noApplicability

example : ¬ RevisedParticularTermRouteByCanon1362p1i3 (revisedParticular1362ForBatch007 100) ⟨.year,3⟩ := by
  intro h
  rcases h.2.1.2 with ⟨_,_,set,_⟩
  have wrong : (⟨.year,3⟩ : PrescriptionTermByCanon1362) = ⟨.day,90⟩ := set.2.2
  contradiction

example : ¬ RevisedParticularTermCriminalActionExtinguishedByCanon1362p1i3
    (revisedParticular1362ForBatch007 99) ⟨.day,90⟩ := by
  intro h
  have early : 100 ≤ 99 := h.2.2.2.1.2.2
  omega

-- c.1362 §2 original: actual start day of completed or ceased permanent/habitual delict.
def cessation1362StartForBatch007 (kind : OffensePatternReviewByCanon1362p2) : PrescriptionStartDayReviewByCanon1362p2 :=
  ⟨⟨2030,1,20⟩,fun _ _ => kind,
    fun o d day => o.key = "offender" ∧ d.key = "delict" ∧ day.year = 2030 ∧ day.month = 1 ∧ day.day = 1,
    fun o d day => o.key = "offender" ∧ d.key = "delict" ∧ day.year = 2030 ∧ day.month = 1 ∧ day.day = 20,
    fun o d day t => o.key = "offender" ∧ d.key = "delict" ∧ day.year = 2030 ∧ day.month = 1 ∧ day.day = 20 ∧ t.tick = 20⟩

def originalCessation1362ForBatch007 (kind : OffensePatternReviewByCanon1362p2) : OriginalGeneralPrescriptionCaseByCanon1362p1 :=
  { original1362GeneralForBatch007 100 with
    startReview := cessation1362StartForBatch007 kind
    timeReview := { c1362CompletionForBatch007 100 with start := ⟨20⟩ } }

example : OriginalPrescriptionStartEstablishedByCanon1362p2 (original1362GeneralForBatch007 100) :=
  canon1362p2_1983_noncontinuing_offense_clock_begins_at_commission_day _
    ⟨rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : OriginalPrescriptionStartEstablishedByCanon1362p2 (originalCessation1362ForBatch007 .permanent) :=
  canon1362p2_1983_permanent_or_habitual_clock_begins_at_cessation _
    ⟨rfl,rfl,rfl⟩ (Or.inl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : OriginalPrescriptionStartEstablishedByCanon1362p2 (originalCessation1362ForBatch007 .habitual) :=
  canon1362p2_1983_permanent_or_habitual_clock_begins_at_cessation _
    ⟨rfl,rfl,rfl⟩ (Or.inr rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : ¬ OriginalPrescriptionStartEstablishedByCanon1362p2
    { originalCessation1362ForBatch007 .permanent with startReview :=
      { cessation1362StartForBatch007 .permanent with actualCessationDay := fun _ _ _ => False } } :=
  canon1362p2_1983_continuing_offense_without_cessation_has_no_established_start _ (Or.inl rfl) id

example : ¬ OriginalPrescriptionStartEstablishedByCanon1362p2
    { originalCessation1362ForBatch007 .habitual with startReview :=
      { cessation1362StartForBatch007 .habitual with startDay := ⟨2030,1,1⟩ } } := by
  intro h
  rcases h.2.1 with completed | continuing
  · have wrong : OffensePatternReviewByCanon1362p2.habitual = .completedNoncontinuing := completed.1
    contradiction
  · have wrong : (1 : Nat) = 20 := continuing.2.2.2.2.2
    contradiction

example : ¬ OriginalPrescriptionStartEstablishedByCanon1362p2
    { originalCessation1362ForBatch007 .permanent with timeReview := { c1362CompletionForBatch007 100 with start := ⟨10⟩ } } := by
  intro h
  have wrong : (10 : Nat) = 20 := h.2.2.2.2.2.2.2
  contradiction

-- c.1362 §2 revised: independently reviewed statutory day and explicit alternative legal start.
example : RevisedPrescriptionStartEstablishedByCanon1362p2 (revised1362GeneralForBatch007 100) :=
  canon1362p2_completed_offense_starts_on_commission_day _
    ⟨rfl,rfl,rfl⟩ ⟨True.intro,fun h => h.elim (fun _ no => no.1)⟩ rfl
    ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : RevisedPrescriptionStartEstablishedByCanon1362p2
    { revised1362GeneralForBatch007 100 with
      startReview := cessation1362StartForBatch007 .permanent
      timeReview := { c1362CompletionForBatch007 100 with start := ⟨20⟩ } } :=
  canon1362p2_permanent_or_habitual_offense_starts_at_cessation _
    ⟨rfl,rfl,rfl⟩ ⟨True.intro,fun h => h.elim (fun _ no => no.1)⟩ (Or.inl rfl)
    ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def c1362AlternativeLawForBatch007 : CanonLaw.Ontology.VersionId :=
  ⟨⟨⟨⟨"local code"⟩,1⟩,none,none⟩,"alternative start law"⟩

def c1362AlternateStartReviewForBatch007 : RevisedContraryStartRuleReviewByCanon1362p2 :=
  ⟨fun _ _ _ => True,
    fun law o d a => law = c1362AlternativeLawForBatch007 ∧ o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action",
    fun law o d a => law = c1362AlternativeLawForBatch007 ∧ o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action",
    fun law o d a day => law = c1362AlternativeLawForBatch007 ∧ o.key = "offender" ∧ d.key = "delict" ∧
      a.key = "criminal action" ∧ day = ⟨2030,1,5⟩⟩

def c1362AlternateStartCaseForBatch007 : RevisedGeneralPrescriptionCaseByCanon1362p1 :=
  { revised1362GeneralForBatch007 100 with
    contraryStartReview := c1362AlternateStartReviewForBatch007
    startReview := { commission1362StartForBatch007 with
      startDay := ⟨2030,1,5⟩
      pattern := fun _ _ => .unreviewed
      reviewedStartInstantCorrespondsToDay := fun o d day t =>
        o.key = "offender" ∧ d.key = "delict" ∧ day = ⟨2030,1,5⟩ ∧ t.tick = 15 }
    timeReview := { c1362CompletionForBatch007 100 with start := ⟨15⟩ } }

example : ¬ RevisedDefaultStartRuleAvailableByCanon1362p2 c1362AlternateStartCaseForBatch007 :=
  canon1362p2_applicable_different_start_rule_displaces_default _ c1362AlternativeLawForBatch007
    ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : RevisedPrescriptionStartEstablishedByCanon1362p2 c1362AlternateStartCaseForBatch007 :=
  canon1362p2_actual_reviewed_alternative_start_day_controls _
    ⟨rfl,rfl,rfl⟩
    ⟨⟨c1362AlternativeLawForBatch007,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,
     fun _ known => ⟨known.1.1,rfl,rfl,rfl,rfl⟩,fun _ _ _ established => established.2.2.2.2⟩
    ⟨rfl,rfl,rfl,rfl⟩

example : ¬ RevisedPrescriptionStartEstablishedByCanon1362p2
    { c1362AlternateStartCaseForBatch007 with contraryStartReview :=
      { c1362AlternateStartReviewForBatch007 with actualStartDayUnderRule := fun _ _ _ _ _ => False } } := by
  intro h
  rcases h.2.1 with defaultRoute | alternative
  · exact defaultRoute.1.2 ⟨c1362AlternativeLawForBatch007,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  · rcases alternative.1 with ⟨law,known⟩
    exact alternative.2.1 law known

example : ¬ RevisedPrescriptionStartEstablishedByCanon1362p2
    { revised1362GeneralForBatch007 100 with contraryStartReview :=
      { noContrary1362StartForBatch007 with reviewedNoOtherStartRule := fun _ _ _ => False } } := by
  intro h
  rcases h.2.1 with defaultRoute | alternative
  · exact defaultRoute.1.1
  · rcases alternative.1 with ⟨_,known⟩
    exact known.1

-- c.1362 §3 revised: same actual Book VII trigger, exact suspension and accumulated elapsed time.
def c1362SuspensionForBatch007 (evaluation : Nat) (status : SuspensionProcessReviewByCanon1362p3) :
    BookVIIActionPrescriptionGateByCanon1362p3 :=
  ⟨c1362CriminalActionForBatch007,⟨"process"⟩,⟨"trigger"⟩,⟨30⟩,⟨10⟩,⟨evaluation⟩,
    fun o a p event t => o.key = "offender" ∧ a.key = "criminal action" ∧ p.key = "process" ∧
      event.key = "trigger" ∧ t.tick = 30,
    ⟨"libellus"⟩,⟨25⟩,
    fun o a p lib t => o.key = "offender" ∧ a.key = "criminal action" ∧ p.key = "process" ∧
      lib.key = "libellus" ∧ t.tick = 25,
    fun o a p lib event t => o.key = "offender" ∧ a.key = "criminal action" ∧ p.key = "process" ∧
      lib.key = "libellus" ∧ event.key = "trigger" ∧ t.tick = 30,
    fun o a p event t => o.key = "offender" ∧ a.key = "criminal action" ∧ p.key = "process" ∧
      event.key = "trigger" ∧ t.tick = 30,
    fun _ _ _ _ _ => False,
    fun o d a t => o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action" ∧ t.tick = 30,
    fun a p start finish => a.key = "criminal action" ∧ p.key = "process" ∧ start.tick = 30 ∧ finish.tick = 60,
    ⟨60⟩,fun _ _ => status⟩

theorem c1362CitationTriggerForBatch007 (evaluation : Nat) (status : SuspensionProcessReviewByCanon1362p3) :
    BookVIITriggerForPrescriptionSuspensionByCanon1362p3 (c1362SuspensionForBatch007 evaluation status) :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

example : BookVIITriggerForPrescriptionSuspensionByCanon1362p3
    { c1362SuspensionForBatch007 100 .continuingThroughEvaluation with citedAccordingToCanon1723 := fun _ _ _ _ _ => False } :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
    Or.inr (Or.inl ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩)⟩

example : BookVIITriggerForPrescriptionSuspensionByCanon1362p3
    { c1362SuspensionForBatch007 100 .continuingThroughEvaluation with
      citedAccordingToCanon1723 := fun _ _ _ _ _ => False
      informedOfSameLibellusUnderCanon1507p3 := fun _ _ _ _ _ _ => False
      observingCanon1720p1ForSameProceeding := fun _ _ _ _ _ => True } :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,Or.inr (Or.inr ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,True.intro⟩)⟩

def c1362NoTriggerForBatch007 : BookVIIActionPrescriptionGateByCanon1362p3 :=
  { c1362SuspensionForBatch007 100 .continuingThroughEvaluation with
    citedAccordingToCanon1723 := fun _ _ _ _ _ => False
    libellus := ⟨"other"⟩ }

theorem c1362NoTriggerProofForBatch007 : ¬ BookVIITriggerForPrescriptionSuspensionByCanon1362p3 c1362NoTriggerForBatch007 := by
  intro h
  rcases h.2.2 with citation | notice | decree
  · exact citation
  · have wrong : ("other" : String) = "libellus" := notice.1.2.2.2.1
    contradiction
  · exact decree.2

example : ¬ PrescriptionSuspendedByCanon1362p3 c1362NoTriggerForBatch007 :=
  canon1362p3_no_book_vii_trigger_no_suspension _ c1362NoTriggerProofForBatch007

example : ¬ PrescriptionClockResumesByCanon1362p3 c1362NoTriggerForBatch007 := by
  intro h
  rcases h with ⟨_,qualified,_⟩
  exact c1362NoTriggerProofForBatch007 qualified.1

example : ¬ BookVIITriggerForPrescriptionSuspensionByCanon1362p3
    { c1362SuspensionForBatch007 100 .continuingThroughEvaluation with actionStillSubsistsAtTrigger := fun _ _ _ _ => False } :=
  fun h => h.2.1

theorem c1362OrdinarySuspensionEndForBatch007 (evaluation : Nat) (afterTrigger : 30 ≤ evaluation) :
    SuspensionEndEstablishedByCanon1362p3 (c1362SuspensionForBatch007 evaluation .continuingThroughEvaluation) ⟨60⟩ :=
  ⟨c1362CitationTriggerForBatch007 _ _,(by change 10 ≤ 30; decide),afterTrigger,(by change 30 < 60; decide),⟨rfl,rfl,rfl,rfl⟩,rfl⟩

example : PrescriptionSuspendedByCanon1362p3 (c1362SuspensionForBatch007 59 .continuingThroughEvaluation) :=
  ⟨⟨60⟩,c1362OrdinarySuspensionEndForBatch007 59 (by decide),by decide⟩

example : PrescriptionClockResumesByCanon1362p3 (c1362SuspensionForBatch007 60 .continuingThroughEvaluation) :=
  canon1362p3_suspension_expires_after_three_years _ (c1362OrdinarySuspensionEndForBatch007 60 (by decide)) (by decide)

example : AccumulatedPrescriptionTimeByCanon1362p3 (c1362SuspensionForBatch007 70 .continuingThroughEvaluation) ⟨60⟩ 30 :=
  ⟨c1362OrdinarySuspensionEndForBatch007 70 (by decide),by decide⟩

example : PrescriptionClockResumesByCanon1362p3 (c1362SuspensionForBatch007 50 (.ceasedAt ⟨45⟩)) :=
  canon1362p3_process_cessation_resumes_prescription_clock _ ⟨45⟩ rfl
    ⟨c1362CitationTriggerForBatch007 _ _,by decide,by decide,by decide,⟨rfl,rfl,rfl,rfl⟩,by decide,by decide,by decide⟩

example : AccumulatedPrescriptionTimeByCanon1362p3 (c1362SuspensionForBatch007 50 (.ceasedAt ⟨45⟩)) ⟨45⟩ 25 :=
  ⟨⟨c1362CitationTriggerForBatch007 _ _,by decide,by decide,by decide,⟨rfl,rfl,rfl,rfl⟩,by decide,by decide,by decide⟩,by decide⟩

def c1362KnownEpisodeClockForBatch007 (evaluation : Nat) : RevisedPrescriptionClockReviewByCanon1362p3 :=
  ⟨fun episode => episode = c1362SuspensionForBatch007 evaluation .continuingThroughEvaluation,
    fun _ _ _ _ _ => True,
    fun episode => episode = c1362SuspensionForBatch007 evaluation .continuingThroughEvaluation,
    fun o d a term start now count finish =>
      o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action" ∧ term = ⟨.year,3⟩ ∧
      start.tick = 10 ∧ now.tick = 70 ∧ count = 30 ∧ finish.tick = 70⟩

example (counted : Nat) : ¬ RevisedCountedRunningTimeByCanon1362p3 c1362CriminalActionForBatch007
    (c1362CompletionForBatch007 50) (c1362KnownEpisodeClockForBatch007 50) counted := by
  intro h
  rcases h with noSuspension | ⟨episode,finish,known,_,accumulated,ended⟩
  · exact noSuspension.2.1 ⟨c1362SuspensionForBatch007 50 .continuingThroughEvaluation,
      rfl,rfl,rfl,rfl,rfl,rfl,by decide,c1362CitationTriggerForBatch007 _ _⟩
  · have same : episode = c1362SuspensionForBatch007 50 .continuingThroughEvaluation := known.1
    subst episode
    have endpoint : finish = ⟨60⟩ := accumulated.1.2.2.2.2.2
    subst finish
    have wrong : 60 ≤ 50 := ended
    omega

def c1362SuspendedGeneralForBatch007 : RevisedGeneralPrescriptionCaseByCanon1362p1 :=
  { revised1362GeneralForBatch007 70 with
    clockReview := c1362KnownEpisodeClockForBatch007 70
    timeReview := { c1362CompletionForBatch007 70 with
      completion := ⟨70⟩
      reviewedTermCompletion := fun o d a term start finish =>
        o.key = "offender" ∧ d.key = "delict" ∧ a.key = "criminal action" ∧
          term = ⟨.year,3⟩ ∧ start.tick = 10 ∧ finish.tick = 70 } }

example : RevisedGeneralCriminalActionExtinguishedByCanon1362p1 c1362SuspendedGeneralForBatch007 :=
  canon1362p1_general_action_period_is_three_years _
    ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,(fun h => h.elim (fun _ no => no)),fun h => h.elim (fun _ no => no.1)⟩
    ⟨⟨⟨rfl,rfl,rfl⟩,Or.inl ⟨⟨True.intro,fun h => h.elim (fun _ no => no.1)⟩,
      Or.inl ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
      ⟨⟨by decide,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide⟩,
        ⟨30,Or.inr ⟨c1362SuspensionForBatch007 70 .continuingThroughEvaluation,⟨60⟩,
          ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,c1362CitationTriggerForBatch007 _ _⟩,rfl,
          ⟨c1362OrdinarySuspensionEndForBatch007 70 (by decide),by decide⟩,by decide⟩,
          ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩⟩⟩

-- c.1363 §1 original: actual final condemnatory judgment and same timely notification survey.
def c1363ScopeForBatch007 : ExecutionPrescriptionCaseByCanon1363 :=
  ⟨⟨"offender"⟩,⟨"delict"⟩,⟨"penalty"⟩,⟨"criminal action"⟩,⟨"execution action"⟩,⟨"judgment"⟩,
    fun o d p a x j => o.key = "offender" ∧ d.key = "delict" ∧ p.key = "penalty" ∧ a.key = "criminal action" ∧
      x.key = "execution action" ∧ j.key = "judgment"⟩

def c1363TimeForBatch007 (track : ExecutionPrescriptionSourceTrackByCanon1363) (evaluation : Nat) :
    ExecutionPrescriptionTimeReviewByCanon1363 :=
  ⟨⟨.year,5⟩,⟨2030,1,1⟩,⟨10⟩,⟨100⟩,⟨evaluation⟩,
    fun reviewed o d p a term => reviewed = track ∧ o.key = "offender" ∧ d.key = "delict" ∧
      p.key = "penalty" ∧ a.key = "criminal action" ∧ term = ⟨.year,5⟩,
    fun j day start => j.key = "judgment" ∧ day = ⟨2030,1,1⟩ ∧ start.tick = 10,
    fun x j term start finish => x.key = "execution action" ∧ j.key = "judgment" ∧ term = ⟨.year,5⟩ ∧
      start.tick = 10 ∧ finish.tick = 100⟩

def c1363JudicialForBatch007 (notice : Option Nat) : JudicialExecutionReviewByCanon1363p1 :=
  ⟨fun j o p => j.key = "judgment" ∧ o.key = "offender" ∧ p.key = "penalty",
    fun j day => j.key = "judgment" ∧ day = ⟨2030,1,1⟩,
    fun judge j d o p => judge = .physical ⟨"judge"⟩ ∧ j.key = "judgment" ∧ d.key = "decree" ∧
      o.key = "offender" ∧ p.key = "penalty",
    fun o d t => o.key = "offender" ∧ d.key = "decree" ∧ notice = some t.tick,
    fun o j deadline => o.key = "offender" ∧ j.key = "judgment" ∧ deadline.tick = 100⟩

def original1363ForBatch007 (notice : Option Nat) (evaluation : Nat) : OriginalExecutionLimitByCanon1363 :=
  ⟨c1363ScopeForBatch007,c1363TimeForBatch007 .original1983 evaluation,c1363JudicialForBatch007 notice,
    ⟨fun _ _ _ => False,fun _ _ => False,fun _ _ _ _ => False,fun _ _ _ => False,fun _ _ _ => False⟩⟩

theorem c1363NoNoticeForBatch007 (evaluation : Nat) :
    NoTimelyJudicialExecutionNotificationByCanon1363p1
      (original1363ForBatch007 none evaluation).base (original1363ForBatch007 none evaluation).timeReview
      (original1363ForBatch007 none evaluation).judicialReview := by
  constructor
  · exact ⟨rfl,rfl,rfl⟩
  · intro h
    rcases h with ⟨_,_,_,_,notice,_⟩
    have wrong : (none : Option Nat) = some _ := notice.2.2
    contradiction

example : OriginalExecutionActionExtinguishedByCanon1363 (original1363ForBatch007 none 100) :=
  canon1363p1_1983_unnotified_execution_after_original_term_extinguishes_action _
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (c1363NoNoticeForBatch007 _)
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,by decide,by decide⟩

example : ¬ NoTimelyJudicialExecutionNotificationByCanon1363p1
    (original1363ForBatch007 (some 100) 100).base (original1363ForBatch007 (some 100) 100).timeReview
    (original1363ForBatch007 (some 100) 100).judicialReview :=
  canon1363p1_1983_timely_same_sentence_execution_notice_excludes_judicial_expiry _
    ⟨.physical ⟨"judge"⟩,⟨"decree"⟩,⟨100⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,by decide⟩

example : NoTimelyJudicialExecutionNotificationByCanon1363p1
    (original1363ForBatch007 (some 101) 101).base (original1363ForBatch007 (some 101) 101).timeReview
    (original1363ForBatch007 (some 101) 101).judicialReview := by
  constructor
  · exact ⟨rfl,rfl,rfl⟩
  · intro h
    rcases h with ⟨_,_,time,_,notice,timely⟩
    have late : 101 = time.tick := Option.some.inj notice.2.2
    have bound : time.tick ≤ 100 := timely
    omega

example : ¬ ExecutionPeriodElapsedByCanon1363 (original1363ForBatch007 none 99).base
    (original1363ForBatch007 none 99).timeReview .original1983 := by
  intro h
  have early : 100 ≤ 99 := h.2.2.2.2
  omega

example : ¬ NoTimelyJudicialExecutionNotificationByCanon1363p1
    c1363ScopeForBatch007 (c1363TimeForBatch007 .original1983 100)
    { c1363JudicialForBatch007 none with completeNotificationReviewThroughDeadline := fun _ _ _ => False } :=
  fun h => h.1

-- c.1363 §1 revised: same judgment actual expiration, complete negative notice review.
def revised1363ForBatch007 (notice : Option Nat) (evaluation : Nat) : PenaltyExecutionLimitationByCanon1363 :=
  ⟨c1363ScopeForBatch007,c1363TimeForBatch007 .revised2021 evaluation,c1363JudicialForBatch007 notice,
    ⟨fun _ _ _ => False,fun _ _ => False,fun _ _ _ _ => False,fun _ _ _ => False,fun _ _ _ => False⟩⟩

theorem revised1363NoNoticeForBatch007 (evaluation : Nat) :
    NoTimelyJudicialExecutionNotificationByCanon1363p1
      (revised1363ForBatch007 none evaluation).base (revised1363ForBatch007 none evaluation).timeReview
      (revised1363ForBatch007 none evaluation).judicialReview := by
  constructor
  · exact ⟨rfl,rfl,rfl⟩
  · intro h
    rcases h with ⟨_,_,_,_,notice,_⟩
    have wrong : (none : Option Nat) = some _ := notice.2.2
    contradiction

example : ExecutionActionExtinguishedByCanon1363 (revised1363ForBatch007 none 100) :=
  canon1363_unnotified_execution_decree_after_limitation_extinguishes_enforcement _
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (revised1363NoNoticeForBatch007 _)
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,by decide,by decide⟩

example : ¬ JudicialExecutionActionExtinguishedByCanon1363p1 (revised1363ForBatch007 (some 100) 100) :=
  canon1363_timely_execution_notice_blocks_extinction_by_this_rule _
    ⟨.physical ⟨"judge"⟩,⟨"decree"⟩,⟨100⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,by decide⟩

example : ¬ JudicialExecutionActionExtinguishedByCanon1363p1
    { revised1363ForBatch007 none 100 with timeReview := { c1363TimeForBatch007 .revised2021 100 with finalityDay := ⟨2030,1,2⟩ } } := by
  intro h
  have wrong : (⟨2030,1,2⟩ : CanonLaw.Ontology.CalendarDate) = ⟨2030,1,1⟩ := h.1.2.2.2
  contradiction

example : ¬ JudicialExecutionActionExtinguishedByCanon1363p1
    { revised1363ForBatch007 none 100 with base := { c1363ScopeForBatch007 with decision := ⟨"other judgment"⟩ } } := by
  intro h
  have wrong : ("other judgment" : String) = "judgment" := h.1.1.2.2.2.2.2
  contradiction

example : ¬ ExecutionPeriodElapsedByCanon1363 (revised1363ForBatch007 none 99).base
    (revised1363ForBatch007 none 99).timeReview .revised2021 := by
  intro h
  have early : 100 ≤ 99 := h.2.2.2.2
  omega

-- c.1363 §2 original: actual imposition, adapted same-decree notice and completed original term.
def c1363AdaptedForBatch007 (notice : Option Nat) : ExtrajudicialExecutionReviewByCanon1363p2 :=
  ⟨fun j o p => j.key = "judgment" ∧ o.key = "offender" ∧ p.key = "penalty",
    fun j day => j.key = "judgment" ∧ day = ⟨2030,1,1⟩,
    fun j d o p => j.key = "judgment" ∧ d.key = "adapted instrument" ∧ o.key = "offender" ∧ p.key = "penalty",
    fun o d t => o.key = "offender" ∧ d.key = "adapted instrument" ∧ notice = some t.tick,
    fun o j deadline => o.key = "offender" ∧ j.key = "judgment" ∧ deadline.tick = 100⟩

def original1363AdaptedForBatch007 (notice : Option Nat) (evaluation : Nat) : OriginalExecutionLimitByCanon1363 :=
  { original1363ForBatch007 none evaluation with
    judicialReview := ⟨fun _ _ _ => False,fun _ _ => False,fun _ _ _ _ _ => False,fun _ _ _ => False,fun _ _ _ => False⟩,
    extrajudicialReview := c1363AdaptedForBatch007 notice }

theorem c1363AdaptedAbsentForBatch007 (evaluation : Nat) :
    NoTimelyExtrajudicialExecutionNotificationByCanon1363p2 (original1363AdaptedForBatch007 none evaluation).base
      (original1363AdaptedForBatch007 none evaluation).timeReview (original1363AdaptedForBatch007 none evaluation).extrajudicialReview := by
  constructor
  · exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨_,_,_,notice,_⟩
    have wrong : (none : Option Nat) = some _ := notice.2.2
    contradiction

example : OriginalExecutionActionExtinguishedByCanon1363 (original1363AdaptedForBatch007 none 100) :=
  canon1363p2_1983_extra_judicial_decree_uses_same_execution_term _
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (c1363AdaptedAbsentForBatch007 _)
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,by decide,by decide⟩

example : ¬ OriginalExecutionActionExtinguishedByCanon1363 (original1363AdaptedForBatch007 (some 100) 100) := by
  intro h
  cases h with
  | afterFinalSentence scope _ _ => exact scope.2.1
  | afterExtraJudicialDecree _ absent _ =>
      exact absent.2 ⟨⟨"adapted instrument"⟩,⟨100⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,by decide⟩

example : ¬ ExtrajudicialExecutionScopeByCanon1363p2 c1363ScopeForBatch007 (c1363TimeForBatch007 .original1983 100)
    { c1363AdaptedForBatch007 none with actualDecreeImposingPenalty := fun _ _ _ => False } :=
  fun h => h.2.1

example : ¬ NoTimelyExtrajudicialExecutionNotificationByCanon1363p2 c1363ScopeForBatch007
    (c1363TimeForBatch007 .original1983 100)
    { c1363AdaptedForBatch007 none with completeAdaptedNoticeReviewThroughDeadline := fun _ _ _ => False } :=
  fun h => h.1

-- c.1363 §2 revised: imposed decree only, adapted deadline and notice tied to the same instrument.
def revised1363AdaptedForBatch007 (notice : Option Nat) (evaluation : Nat) : PenaltyExecutionLimitationByCanon1363 :=
  { revised1363ForBatch007 none evaluation with
    judicialReview := ⟨fun _ _ _ => False,fun _ _ => False,fun _ _ _ _ _ => False,fun _ _ _ => False,fun _ _ _ => False⟩,
    extrajudicialReview := c1363AdaptedForBatch007 notice }

example : ExecutionActionExtinguishedByCanon1363 (revised1363AdaptedForBatch007 none 100) :=
  canon1363_extra_judicial_penalty_uses_same_execution_limitation _
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (c1363AdaptedAbsentForBatch007 100)
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,by decide,by decide⟩

example : ¬ ExtrajudicialExecutionActionExtinguishedByCanon1363p2 (revised1363AdaptedForBatch007 (some 100) 100) :=
  canon1363p2_timely_adapted_notice_blocks_extrajudicial_extinction _
    ⟨⟨"adapted instrument"⟩,⟨100⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,by decide⟩

example : ¬ ExecutionActionExtinguishedByCanon1363
    { revised1363AdaptedForBatch007 none 100 with
      extrajudicialReview := { c1363AdaptedForBatch007 none with actualDecreeImposingPenalty := fun _ _ _ => False } } := by
  intro h
  exact h.elim (fun judicial => judicial.1.2.1) (fun extra => extra.1.2.1)

example : ¬ ExtrajudicialExecutionActionExtinguishedByCanon1363p2 (revised1363AdaptedForBatch007 none 99) := by
  intro h
  have early : 100 ≤ 99 := h.2.2.2.2.2.2
  omega

example : NoTimelyExtrajudicialExecutionNotificationByCanon1363p2 (revised1363AdaptedForBatch007 (some 101) 101).base
    (revised1363AdaptedForBatch007 (some 101) 101).timeReview (revised1363AdaptedForBatch007 (some 101) 101).extrajudicialReview := by
  constructor
  · exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨_,atTime,_,notice,timely⟩
    have late : 101 = atTime.tick := Option.some.inj notice.2.2
    have bound : atTime.tick ≤ 100 := timely
    omega

-- c.1364 §1 original: office-removal effect is separate; additional penalties have the original clerical scope.
def c1364FaithForBatch007 (kind : FaithOffenseKindByCanon1364) : FaithOffenseCaseByCanon1364 :=
  ⟨⟨"offender"⟩,⟨"faith offense"⟩,kind,
    fun o d k => o.key = "offender" ∧ d.key = "faith offense" ∧ k = kind,
    fun o d => o.key = "offender" ∧ d.key = "faith offense",
    fun track o d => track = .original1983 ∧ o.key = "offender" ∧ d.key = "faith offense",
    fun _ _ _ => False⟩

def original1364ForBatch007 (cleric : Bool) (kind : OriginalListedExpiatoryKindByCanon1336) : OriginalFaithOffenseByCanon1364 :=
  ⟨c1364FaithForBatch007 .apostasy,⟨⟨"additional"⟩,.otherPenalty,fun _ _ _ => False,fun _ _ _ => False,fun _ => False,fun _ _ _ _ _ => False⟩,
    fun o => cleric = true ∧ o.key = "offender",⟨"penalty"⟩,kind,
    fun o d p k => o.key = "offender" ∧ d.key = "faith offense" ∧ p.key = "penalty" ∧ k = kind⟩

example : OriginalAutomaticExcommunicationByCanon1364p1 (original1364ForBatch007 false .residenceProhibitionOrPrescription) :=
  canon1364p1_1983_established_faith_offense_and_automatic_conditions_incurs_excommunication _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ ⟨rfl,rfl,rfl⟩

example : ¬ ConcurrentOfficeRemovalPreservedByCanon1364p1 (original1364ForBatch007 false .residenceProhibitionOrPrescription).base ⟨"no office"⟩ :=
  fun h => h

example : OriginalSupplementalPenaltyPermittedByCanon1364p1 (original1364ForBatch007 true .prohibitionOfExercise) :=
  ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨rfl,rfl⟩,Or.inr (Or.inr rfl),⟨rfl,rfl,rfl,rfl⟩⟩

example : ¬ OriginalSupplementalPenaltyPermittedByCanon1364p1 (original1364ForBatch007 false .deprivationOfOfficePowerRightOrHonor) := by
  intro h
  have wrong : false = true := h.2.1.1
  contradiction

example : ¬ OriginalSupplementalPenaltyPermittedByCanon1364p1 (original1364ForBatch007 true .penalTransferToAnotherOffice) := by
  intro h
  rcases h.2.2.1 with a | b | c <;> contradiction

example : ¬ OriginalSupplementalPenaltyPermittedByCanon1364p1
    { original1364ForBatch007 true .prohibitionOfExercise with base :=
      { c1364FaithForBatch007 .apostasy with actualExternalOffenseUnderCanon751 := fun _ _ _ => False } } :=
  fun h => h.1.1

example : ¬ OriginalAutomaticExcommunicationByCanon1364p1
    { original1364ForBatch007 false .residenceProhibitionOrPrescription with base :=
      { c1364FaithForBatch007 .apostasy with reviewedGeneralAutomaticPenaltyConditions := fun _ _ _ => False } } :=
  fun h => h.2

-- c.1364 §1 revised: new non-cleric-specific supplemental penalty route, no office prerequisite.
def revised1364FaithForBatch007 : FaithOffenseCaseByCanon1364 :=
  { c1364FaithForBatch007 .heresy with
    reviewedGeneralAutomaticPenaltyConditions := fun track o d => track = .revised2021 ∧ o.key = "offender" ∧ d.key = "faith offense" }

example : ExcommunicationIncurredByCanon1364p1 ⟨revised1364FaithForBatch007,⟨⟨"additional"⟩,.otherPenalty,fun _ _ _ => False,fun _ _ _ => False,fun _ => False,fun _ _ _ _ _ => False⟩⟩ :=
  canon1364p1_named_faith_offense_with_imputability_and_automatic_conditions_incurs_censure _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ ⟨rfl,rfl,rfl⟩

example : ¬ ExcommunicationIncurredByCanon1364p1
    ⟨{ revised1364FaithForBatch007 with actualExternalOffenseUnderCanon751 := fun _ _ _ => False },⟨⟨"additional"⟩,.otherPenalty,fun _ _ _ => False,fun _ _ _ => False,fun _ => False,fun _ _ _ _ _ => False⟩⟩ :=
  canon1364p1_unestablished_offense_does_not_trigger_automatic_excommunication _ (fun h => h)

def revised1364SupplementalForBatch007 (kind : ExpiatoryPenaltyKindByCanon1336) : RevisedSupplementalFaithPenaltyByCanon1364p1 :=
  ⟨revised1364FaithForBatch007,⟨"supplemental penalty"⟩,⟨kind,.fixedTerm⟩,
    fun o d p descriptor => o.key = "offender" ∧ d.key = "faith offense" ∧ p.key = "supplemental penalty" ∧ descriptor.kind = kind⟩

example : RevisedSupplementalPenaltyPermittedByCanon1364p1 (revised1364SupplementalForBatch007 .ecclesiasticalFine) :=
  canon1364p1_2021_supplemental_penalty_within_referenced_paragraphs_is_available _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (by decide) ⟨rfl,rfl,rfl,rfl⟩

example : RevisedSupplementalPenaltyPermittedByCanon1364p1 (revised1364SupplementalForBatch007 .prohibitResidence) :=
  canon1364p1_2021_supplemental_penalty_within_referenced_paragraphs_is_available _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (by decide) ⟨rfl,rfl,rfl,rfl⟩

example : RevisedSupplementalPenaltyPermittedByCanon1364p1 (revised1364SupplementalForBatch007 .depriveOfficeOrFunction) :=
  canon1364p1_2021_supplemental_penalty_within_referenced_paragraphs_is_available _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (by decide) ⟨rfl,rfl,rfl,rfl⟩

example : ¬ RevisedSupplementalPenaltyPermittedByCanon1364p1 (revised1364SupplementalForBatch007 .dismissFromClericalState) :=
  fun h => h.2.1 rfl

example : ¬ RevisedSupplementalPenaltyPermittedByCanon1364p1
    { revised1364SupplementalForBatch007 .ecclesiasticalFine with proposedPenalty := ⟨"unrelated penalty"⟩ } := by
  intro h
  have wrong : ("unrelated penalty" : String) = "supplemental penalty" := h.2.2.2.2.1
  contradiction

-- c.1364 §2 original: prolonged contumacy OR scandal must call for the actual extra penalty.
def c1364AdditionalForBatch007 (track : FaithOffenseSourceTrackByCanon1364)
    (contumacy scandal cleric : Bool) (kind : AdditionalFaithPenaltyKindByCanon1364p2) : AdditionalFaithPenaltyReviewByCanon1364p2 :=
  ⟨⟨"additional"⟩,kind,
    fun o d p => contumacy = true ∧ o.key = "offender" ∧ d.key = "faith offense" ∧ p.key = "additional",
    fun o d p => scandal = true ∧ o.key = "offender" ∧ d.key = "faith offense" ∧ p.key = "additional",
    fun o => cleric = true ∧ o.key = "offender",
    fun source o d p k => source = track ∧ o.key = "offender" ∧ d.key = "faith offense" ∧ p.key = "additional" ∧ k = kind⟩

def original1364AdditionalForBatch007 (contumacy scandal cleric : Bool) (kind : AdditionalFaithPenaltyKindByCanon1364p2) : OriginalFaithOffenseByCanon1364 :=
  { original1364ForBatch007 cleric .prohibitionOfExercise with
    additionalReview := c1364AdditionalForBatch007 .original1983 contumacy scandal cleric kind }

example : OriginalAdditionalPenaltyPermittedByCanon1364p2 (original1364AdditionalForBatch007 true false true .dismissalFromClericalState) :=
  canon1364p2_1983_qualified_defiant_or_scandalous_faith_offense_permits_addition _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (Or.inl ⟨rfl,rfl,rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ⟨rfl,rfl,rfl,rfl,rfl⟩

example : OriginalAdditionalPenaltyPermittedByCanon1364p2 (original1364AdditionalForBatch007 false true false .otherPenalty) :=
  canon1364p2_1983_qualified_defiant_or_scandalous_faith_offense_permits_addition _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (Or.inr ⟨rfl,rfl,rfl,rfl⟩) (Or.inl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩

example : ¬ OriginalAdditionalPenaltyPermittedByCanon1364p2 (original1364AdditionalForBatch007 false false true .otherPenalty) :=
  canon1364p2_1983_no_contumacy_or_grave_scandal_blocks_addition _ (fun h => Bool.noConfusion h.1) (fun h => Bool.noConfusion h.1)

example : ¬ OriginalAdditionalPenaltyPermittedByCanon1364p2 (original1364AdditionalForBatch007 true false false .dismissalFromClericalState) := by
  intro h
  rcases h.2.2.1 with kind | cleric
  · contradiction
  · have wrong : false = true := cleric.1
    contradiction

example : ¬ OriginalAdditionalPenaltyPermittedByCanon1364p2
    { original1364AdditionalForBatch007 true false true .otherPenalty with base :=
      { c1364FaithForBatch007 .apostasy with actualExternalOffenseUnderCanon751 := fun _ _ _ => False } } :=
  fun h => h.1.1

-- c.1364 §2 revised: both alternative grounds, independent from §1 catalogue.
def revised1364AdditionalForBatch007 (contumacy scandal cleric : Bool) (kind : AdditionalFaithPenaltyKindByCanon1364p2) : FaithOffenseAssessmentByCanon1364 :=
  ⟨revised1364FaithForBatch007,c1364AdditionalForBatch007 .revised2021 contumacy scandal cleric kind⟩

example : AdditionalPenaltyPermittedByCanon1364p2 (revised1364AdditionalForBatch007 true false true .dismissalFromClericalState) :=
  canon1364p2_2021_qualified_defiant_or_scandalous_faith_offense_permits_addition _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (Or.inl ⟨rfl,rfl,rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ⟨rfl,rfl,rfl,rfl,rfl⟩

example : AdditionalPenaltyPermittedByCanon1364p2 (revised1364AdditionalForBatch007 false true false .otherPenalty) :=
  canon1364p2_2021_qualified_defiant_or_scandalous_faith_offense_permits_addition _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩ (Or.inr ⟨rfl,rfl,rfl,rfl⟩) (Or.inl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩

example : ¬ AdditionalPenaltyPermittedByCanon1364p2 (revised1364AdditionalForBatch007 false false true .otherPenalty) :=
  canon1364p2_no_prolonged_contumacy_or_grave_scandal_no_additional_penalty_route _ (fun h => Bool.noConfusion h.1) (fun h => Bool.noConfusion h.1)

example : ¬ AdditionalPenaltyPermittedByCanon1364p2
    { revised1364AdditionalForBatch007 true false true .otherPenalty with
      additionalReview := c1364AdditionalForBatch007 .original1983 true false true .otherPenalty } := by
  intro h
  have wrong : FaithOffenseSourceTrackByCanon1364.revised2021 = .original1983 := h.2.2.2.1
  contradiction

example : ¬ AdditionalPenaltyPermittedByCanon1364p2 (revised1364AdditionalForBatch007 false true false .dismissalFromClericalState) := by
  intro h
  rcases h.2.2.1 with kind | cleric
  · contradiction
  · have wrong : false = true := cleric.1
    contradiction

-- c.1365 original: guilty forbidden sacred communication, duty independent of actual penalty.
def original1365ForBatch007 (imposed : Bool) : OriginalForbiddenSacredCommunicationByCanon1365 :=
  ⟨⟨"offender"⟩,⟨"forbidden communication"⟩,
    fun o d => o.key = "offender" ∧ d.key = "forbidden communication",
    fun o d => o.key = "offender" ∧ d.key = "forbidden communication",
    fun o d p => imposed = true ∧ o.key = "offender" ∧ d.key = "forbidden communication" ∧ p.key = "just penalty"⟩

example : OriginalJustPenaltyDutyByCanon1365 (original1365ForBatch007 false) :=
  canon1365_1983_forbidden_sacred_communication_creates_just_penalty_duty _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

example : ¬ OriginalJustPenaltyDutyFulfilledByCanon1365 (original1365ForBatch007 false) := by
  intro h
  rcases h.2 with ⟨_,imposed⟩
  have wrong : false = true := imposed.1
  contradiction

example : OriginalJustPenaltyDutyFulfilledByCanon1365 (original1365ForBatch007 true) :=
  ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨⟨"just penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

example : ¬ OriginalJustPenaltyDutyByCanon1365
    { original1365ForBatch007 true with reviewedOriginalGeneralPenaltyConditions := fun _ _ => False } :=
  fun h => h.2

example : ¬ OriginalJustPenaltyDutyByCanon1365
    { original1365ForBatch007 true with delict := ⟨"other communication"⟩ } := by
  intro h
  have wrong : ("other communication" : String) = "forbidden communication" := h.1.2
  contradiction

-- c.1365 revised: distinct teaching/rejection routes, same doctrine warning and no retraction.
def revised1365ForBatch007 (category : Canon1365DoctrineCategory) (teach reject outside retract : Bool) : TeachingOffenseAssessmentByCanon1365 :=
  ⟨⟨"offender"⟩,⟨"doctrine offense"⟩,⟨"doctrine"⟩,category,
    fun o d => outside = true ∧ o.key = "offender" ∧ d.key = "doctrine offense",
    fun doctrine => doctrine.key = "doctrine",
    fun o d doctrine => teach = true ∧ o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine",
    fun doctrine => doctrine.key = "doctrine",
    fun doctrine => doctrine.key = "doctrine",
    fun o d doctrine => reject = true ∧ o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine",
    fun authority _ warning o d doctrine => authority = .ordinary ∧ warning.key = "warning" ∧ o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine",
    fun o d doctrine warning => retract = true ∧ o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine" ∧ warning.key = "warning",
    fun o d doctrine warning => o.key = "offender" ∧ d.key = "doctrine offense" ∧ doctrine.key = "doctrine" ∧ warning.key = "warning",
    fun o d => o.key = "offender" ∧ d.key = "doctrine offense"⟩

theorem c1365NoRetractionForBatch007 (category : Canon1365DoctrineCategory) (teach reject : Bool) :
    UnretractedAfterAdmonitionByCanon1365 (revised1365ForBatch007 category teach reject true false) :=
  ⟨.ordinary,.physical ⟨"ordinary"⟩,⟨"warning"⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩

example : RevisedDoctrinePenaltyDutyByCanon1365 (revised1365ForBatch007 .condemnedByRomanPontiffOrEcumenicalCouncil true false true false) :=
  canon1365_2021_unretracted_admonished_doctrine_creates_penalty_duty _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,c1365NoRetractionForBatch007 _ _ _,⟨rfl,rfl⟩⟩

example : RevisedDoctrinePenaltyDutyByCanon1365 (revised1365ForBatch007 .doctrineOfCanon750p2 false true true false) :=
  canon1365_2021_unretracted_admonished_doctrine_creates_penalty_duty _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,c1365NoRetractionForBatch007 _ _ _,⟨rfl,rfl⟩⟩

example : RevisedDoctrinePenaltyDutyByCanon1365 (revised1365ForBatch007 .doctrineOfCanon752 false true true false) :=
  canon1365_2021_unretracted_admonished_doctrine_creates_penalty_duty _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,c1365NoRetractionForBatch007 _ _ _,⟨rfl,rfl⟩⟩

example : ¬ CensureRequiredByCanon1365 (revised1365ForBatch007 .doctrineOfCanon750p2 true false true false) :=
  fun h => Bool.noConfusion h.2.1.2.1

example : ¬ CensureRequiredByCanon1365 (revised1365ForBatch007 .doctrineOfCanon752 false true false false) :=
  fun h => Bool.noConfusion h.1.1

example : ¬ CensureRequiredByCanon1365 (revised1365ForBatch007 .doctrineOfCanon752 false true true true) := by
  apply canon1365_retraction_after_admonition_blocks_this_censure_route
  intro authority actor admonition warning
  exact ⟨rfl,rfl,rfl,rfl,warning.2.1⟩

example : ¬ CensureRequiredByCanon1365
    { revised1365ForBatch007 .doctrineOfCanon752 false true true false with completeReviewOfResponseToAdmonition := fun _ _ _ _ => False } := by
  intro h
  rcases h.2.2.1 with ⟨_,_,_,_,complete,_⟩
  exact complete

def c1365SupplementalForBatch007 (kind : ExpiatoryPenaltyKindByCanon1336) : RevisedSupplementalDoctrinePenaltyByCanon1365 :=
  ⟨revised1365ForBatch007 .doctrineOfCanon752 false true true false,⟨"penalty"⟩,⟨kind,.fixedTerm⟩,
    fun o d p descriptor => o.key = "offender" ∧ d.key = "doctrine offense" ∧ p.key = "penalty" ∧ descriptor.kind = kind⟩

example : RevisedSupplementalPenaltyPermittedByCanon1365 (c1365SupplementalForBatch007 .ecclesiasticalFine) :=
  ⟨canon1365_2021_unretracted_admonished_doctrine_creates_penalty_duty _
    ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,c1365NoRetractionForBatch007 _ _ _,⟨rfl,rfl⟩⟩,
    by decide,⟨rfl,rfl,rfl,rfl⟩⟩

example : ¬ RevisedSupplementalPenaltyPermittedByCanon1365 (c1365SupplementalForBatch007 .dismissFromClericalState) :=
  fun h => h.2.1 rfl

-- c.1366 original: role and purpose tied to particular child and handover, alternatives.
def childHandoverForBatch007 (track : ChildHandoverPenaltySourceTrack) (purpose : ChildHandoverPurpose)
    (parent substitute censure other : Bool) : ChildHandoverOffenseCase :=
  ⟨⟨"offender"⟩,⟨"child"⟩,⟨"handover"⟩,purpose,
    fun o child => parent = true ∧ o.key = "offender" ∧ child.key = "child",
    fun o child => substitute = true ∧ o.key = "offender" ∧ child.key = "child",
    fun o child event p => o.key = "offender" ∧ child.key = "child" ∧ event.key = "handover" ∧ p = purpose,
    fun reviewed o event => reviewed = track ∧ o.key = "offender" ∧ event.key = "handover",
    fun o event p => censure = true ∧ o.key = "offender" ∧ event.key = "handover" ∧ p.key = "censure",
    fun o event p => other = true ∧ o.key = "offender" ∧ event.key = "handover" ∧ p.key = "other"⟩

example : OriginalCensureOrJustPenaltyDutyByCanon1366 (childHandoverForBatch007 .original1366 .baptism true false false false) :=
  canon1366_1983_parental_handover_creates_censure_or_just_penalty_duty _
    (Or.inl ⟨rfl,rfl,rfl⟩) ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : OriginalCensureOrJustPenaltyDutyByCanon1366 (childHandoverForBatch007 .original1366 .education false true false false) :=
  canon1366_1983_parental_handover_creates_censure_or_just_penalty_duty _
    (Or.inr ⟨rfl,rfl,rfl⟩) ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : ChildHandoverPenaltyDutyFulfilled (childHandoverForBatch007 .original1366 .education false true false true) .original1366 :=
  ⟨⟨Or.inr ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,⟨⟨"other"⟩,Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ OriginalCensureOrJustPenaltyDutyByCanon1366 (childHandoverForBatch007 .original1366 .baptism false false false false) :=
  fun h => h.1.elim (fun parent => Bool.noConfusion parent.1) (fun substitute => Bool.noConfusion substitute.1)

example : ¬ OriginalCensureOrJustPenaltyDutyByCanon1366
    { childHandoverForBatch007 .original1366 .baptism true false false false with child := ⟨"other child"⟩ } := by
  intro h
  have wrong : ("other child" : String) = "child" := h.2.1.2.1
  contradiction

example : ¬ ChildHandoverPenaltyDutyFulfilled (childHandoverForBatch007 .original1366 .baptism true false false false) .original1366 := by
  intro h
  rcases h.2 with ⟨_,censure | other⟩
  · exact Bool.noConfusion censure.1
  · exact Bool.noConfusion other.1

-- c.1366 revised: actual recourse against same pontifical act to either source destination.
def revised1366ForBatch007 (destination : AppealDestinationByCanon1366) (imposed : Bool) : AppealAgainstPontificalActByCanon1366 :=
  ⟨⟨"offender"⟩,⟨"recourse"⟩,⟨"papal act"⟩,destination,
    fun act => act.key = "papal act",
    fun o appeal act forum => o.key = "offender" ∧ appeal.key = "recourse" ∧ act.key = "papal act" ∧ forum = destination,
    fun o appeal => o.key = "offender" ∧ appeal.key = "recourse",
    fun o appeal p => imposed = true ∧ o.key = "offender" ∧ appeal.key = "recourse" ∧ p.key = "censure"⟩

example : RevisedAppealCensureDutyByCanon1366 (revised1366ForBatch007 .ecumenicalCouncil false) :=
  canon1366_2021_appeal_against_pontifical_act_creates_censure_duty _
    (canon1366_appeal_to_council_or_college_triggers_censure _ rfl ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩)

example : RevisedAppealCensureDutyFulfilledByCanon1366 (revised1366ForBatch007 .collegeOfBishops true) :=
  ⟨⟨rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨⟨"censure"⟩,rfl,rfl,rfl,rfl⟩⟩

example : ¬ RevisedAppealCensureDutyByCanon1366
    { revised1366ForBatch007 .ecumenicalCouncil false with challengedAct := ⟨"other act"⟩ } := by
  intro h
  have wrong : ("other act" : String) = "papal act" := h.1
  contradiction

example : ¬ RevisedAppealCensureDutyByCanon1366
    { revised1366ForBatch007 .ecumenicalCouncil true with destination := .collegeOfBishops } := by
  intro h
  have wrong : AppealDestinationByCanon1366.collegeOfBishops = .ecumenicalCouncil := h.2.1.2.2.2
  contradiction

example : ¬ RevisedAppealCensureDutyFulfilledByCanon1366 (revised1366ForBatch007 .collegeOfBishops false) := by
  intro h
  rcases h.2 with ⟨_,imposed⟩
  exact Bool.noConfusion imposed.1

-- c.1367 original and separate 1999 authentic interpretation, actual same consecrated species.
def c1367OriginalForBatch007 (abicere interpreted contempt removal retention purpose consecrated cleric automatic : Bool) :
    OriginalConsecratedSpeciesCaseByCanon1367 :=
  ⟨⟨"offender"⟩,⟨"conduct"⟩,⟨"species"⟩,
    fun s => consecrated = true ∧ s.key = "species",
    fun o e s => abicere = true ∧ o.key = "offender" ∧ e.key = "conduct" ∧ s.key = "species",
    fun o e => interpreted = true ∧ o.key = "offender" ∧ e.key = "conduct",
    fun o e s => contempt = true ∧ o.key = "offender" ∧ e.key = "conduct" ∧ s.key = "species",
    fun o e s => removal = true ∧ o.key = "offender" ∧ e.key = "conduct" ∧ s.key = "species",
    fun o e s => retention = true ∧ o.key = "offender" ∧ e.key = "conduct" ∧ s.key = "species",
    fun o e s => purpose = true ∧ o.key = "offender" ∧ e.key = "conduct" ∧ s.key = "species",
    fun o e => o.key = "offender" ∧ e.key = "conduct",
    fun o e => automatic = true ∧ o.key = "offender" ∧ e.key = "conduct",
    fun o => cleric = true ∧ o.key = "offender",
    ⟨"additional penalty"⟩,.clericalDismissal,
    fun o e p k => o.key = "offender" ∧ e.key = "conduct" ∧ p.key = "additional penalty" ∧ k = .clericalDismissal⟩

example : OriginalReservedExcommunicationByCanon1367 (c1367OriginalForBatch007 false true true false false false true false true) :=
  canon1367_1983_three_species_acts_trigger_reserved_automatic_excommunication _
    ⟨⟨rfl,rfl⟩,Or.inl (Or.inr ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩),⟨rfl,rfl⟩⟩ ⟨rfl,rfl,rfl⟩

example : OriginalReservedExcommunicationByCanon1367 (c1367OriginalForBatch007 false false false true false true true false true) :=
  ⟨⟨⟨rfl,rfl⟩,Or.inr ⟨Or.inl ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl⟩⟩

example : OriginalReservedExcommunicationByCanon1367 (c1367OriginalForBatch007 false false false false true true true false true) :=
  ⟨⟨⟨rfl,rfl⟩,Or.inr ⟨Or.inr ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl⟩⟩,⟨rfl,rfl,rfl⟩⟩

example : ¬ OriginalAbicereScopeByCanon1367 (c1367OriginalForBatch007 false false true false false false true false true) :=
  fun h => h.elim (fun direct => Bool.noConfusion direct.1) (fun interpreted => Bool.noConfusion interpreted.1.1)

example : ¬ OriginalAbicereScopeByCanon1367 (c1367OriginalForBatch007 false true false false false false true false true) :=
  fun h => h.elim (fun direct => Bool.noConfusion direct.1) (fun interpreted => Bool.noConfusion interpreted.2.1)

example : ¬ OriginalConsecratedSpeciesOffenseByCanon1367 (c1367OriginalForBatch007 false false false true true false true true true) :=
  fun h => h.2.1.elim
    (fun abicere => abicere.elim (fun direct => Bool.noConfusion direct.1) (fun interpreted => Bool.noConfusion interpreted.1.1))
    (fun removeOrRetain => Bool.noConfusion removeOrRetain.2.1)

example : ¬ OriginalConsecratedSpeciesOffenseByCanon1367 (c1367OriginalForBatch007 false true true false false false false true true) :=
  fun h => Bool.noConfusion h.1.1

example : OriginalClericAdditionalPenaltyPermittedByCanon1367 (c1367OriginalForBatch007 true false false false false false true true false) :=
  canon1367_1983_cleric_may_receive_additional_penalty_including_dismissal _
    ⟨⟨rfl,rfl⟩,Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩),⟨rfl,rfl⟩⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩

example : ¬ OriginalReservedExcommunicationByCanon1367 (c1367OriginalForBatch007 true false false false false false true true false) :=
  fun h => Bool.noConfusion h.2.1

example : ¬ OriginalClericAdditionalPenaltyPermittedByCanon1367 (c1367OriginalForBatch007 true false false false false false true false true) :=
  fun h => Bool.noConfusion h.2.1.1

-- c.1367 revised: same source terms as original c.1366, independently reviewed source track.
example : Canon1367PenaltyDirective (childHandoverForBatch007 .revised1367 .education true false false false) :=
  canon1367_parent_or_guardian_transfer_for_noncatholic_upbringing_creates_penalty_directive _
    (Or.inl ⟨rfl,rfl,rfl⟩) ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : Canon1367PenaltyDirective (childHandoverForBatch007 .revised1367 .baptism false true false false) :=
  canon1367_parent_or_guardian_transfer_for_noncatholic_upbringing_creates_penalty_directive _
    (Or.inr ⟨rfl,rfl,rfl⟩) ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : Canon1367PenaltyDirectiveFulfilled (childHandoverForBatch007 .revised1367 .education false true true false) :=
  ⟨⟨Or.inr ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,⟨⟨"censure"⟩,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : Canon1367PenaltyDirectiveFulfilled (childHandoverForBatch007 .revised1367 .baptism true false false true) :=
  ⟨⟨Or.inl ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,⟨⟨"other"⟩,Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩⟩

example : ¬ Canon1367PenaltyDirective (childHandoverForBatch007 .revised1367 .baptism false false false true) :=
  canon1367_nonresponsible_actor_has_no_penalty_directive _ (fun h => Bool.noConfusion h.1) (fun h => Bool.noConfusion h.1)

example : ¬ Canon1367PenaltyDirective (childHandoverForBatch007 .original1366 .baptism true false false true) := by
  intro h
  have wrong : ChildHandoverPenaltySourceTrack.revised1367 = .original1366 := h.2.2.1
  contradiction

example : ¬ Canon1367PenaltyDirective
    { childHandoverForBatch007 .revised1367 .education true false false true with purpose := .baptism } := by
  intro h
  have wrong : ChildHandoverPurpose.baptism = .education := h.2.1.2.2.2
  contradiction

-- c.1368 original: perjury must arise from the assertion or promise before this authority.
def original1368ForBatch007 (kind : OriginalPerjuryStatementKindByCanon1368) (perjury imposed : Bool) : OriginalPerjuryCaseByCanon1368 :=
  ⟨⟨"offender"⟩,⟨"statement"⟩,⟨"perjury"⟩,.physical ⟨"authority"⟩,kind,
    fun authority => authority = .physical ⟨"authority"⟩,
    fun o statement authority k => o.key = "offender" ∧ statement.key = "statement" ∧ authority = .physical ⟨"authority"⟩ ∧ k = kind,
    fun o d statement => perjury = true ∧ o.key = "offender" ∧ d.key = "perjury" ∧ statement.key = "statement",
    fun o d => o.key = "offender" ∧ d.key = "perjury",
    fun o d p => imposed = true ∧ o.key = "offender" ∧ d.key = "perjury" ∧ p.key = "just penalty"⟩

example : OriginalJustPenaltyDutyByCanon1368 (original1368ForBatch007 .assertion true false) :=
  canon1368_1983_perjury_before_ecclesiastical_authority_requires_just_penalty _ rfl ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

example : OriginalJustPenaltyDutyFulfilledByCanon1368 (original1368ForBatch007 .promise true true) :=
  ⟨⟨rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨⟨"just penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

example : ¬ OriginalJustPenaltyDutyByCanon1368 (original1368ForBatch007 .promise false true) :=
  fun h => Bool.noConfusion h.2.2.1.1

example : ¬ OriginalJustPenaltyDutyByCanon1368
    { original1368ForBatch007 .assertion true false with statement := ⟨"other statement"⟩ } := by
  intro h
  have wrong : ("other statement" : String) = "statement" := h.2.1.2.1
  contradiction

example : ¬ OriginalJustPenaltyDutyFulfilledByCanon1368 (original1368ForBatch007 .assertion true false) := by
  intro h
  rcases h.2 with ⟨_,imposed⟩
  exact Bool.noConfusion imposed.1

-- c.1368 revised: each enumerated medium and offense form, same actual expression and target.
def publicOffenseForBatch007 (track : PublicReligiousOffenseSourceTrack)
    (medium : PublicReligiousOffenseMedium) (form : PublicReligiousOffenseForm) (imposed : Bool) : PublicReligiousOffenseCase :=
  ⟨⟨"offender"⟩,⟨"expression"⟩,⟨"offense"⟩,medium,form,
    fun o a m => o.key = "offender" ∧ a.key = "expression" ∧ m = medium,
    fun o d a f => o.key = "offender" ∧ d.key = "offense" ∧ a.key = "expression" ∧ f = form,
    fun reviewed o d => reviewed = track ∧ o.key = "offender" ∧ d.key = "offense",
    fun o d p => imposed = true ∧ o.key = "offender" ∧ d.key = "offense" ∧ p.key = "just penalty"⟩

example : Canon1368JustPenaltyDirective (publicOffenseForBatch007 .revised1368 .publicSpectacle .blasphemy false) :=
  canon1368_public_expression_with_listed_offense_creates_just_penalty_directive _
    ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : Canon1368JustPenaltyDirective (publicOffenseForBatch007 .revised1368 .publicAssembly .graveInjuryToGoodMorals false) :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

example : Canon1368JustPenaltyDirective (publicOffenseForBatch007 .revised1368 .publiclyPublishedWriting (.insult .religion) false) :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

example : Canon1368JustPenaltyDirective (publicOffenseForBatch007 .revised1368 .otherSocialCommunication (.incitementToHatred .church) false) :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

example : PublicReligiousOffensePenaltyDutyFulfilled (publicOffenseForBatch007 .revised1368 .otherSocialCommunication (.incitementToContempt .religion) true) .revised1368 :=
  ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,⟨⟨"just penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

example : ¬ Canon1368JustPenaltyDirective
    { publicOffenseForBatch007 .revised1368 .publiclyPublishedWriting (.insult .religion) false with actualExpressionInListedMedium := fun _ _ _ => False } :=
  canon1368_no_actual_listed_medium_no_public_offense_penalty_directive _ (fun h => h)

example : ¬ Canon1368JustPenaltyDirective
    { publicOffenseForBatch007 .revised1368 .publicAssembly (.incitementToContempt .religion) true with form := .incitementToContempt .church } := by
  intro h
  have wrong : PublicReligiousOffenseForm.incitementToContempt .church = .incitementToContempt .religion := h.2.1.2.2.2
  contradiction

example : ¬ Canon1368JustPenaltyDirective
    { publicOffenseForBatch007 .revised1368 .otherSocialCommunication .blasphemy true with expression := ⟨"unrelated"⟩ } := by
  intro h
  have wrong : ("unrelated" : String) = "expression" := h.2.1.2.2.1
  contradiction

-- c.1369 original: independently assessed original track on identical source grammar.
example : OriginalJustPenaltyDutyByCanon1369 (publicOffenseForBatch007 .original1369 .publicAssembly (.incitementToContempt .church) false) :=
  canon1369_1983_four_public_offense_forms_require_just_penalty _ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩

example : OriginalJustPenaltyDutyByCanon1369 (publicOffenseForBatch007 .original1369 .otherSocialCommunication .blasphemy false) :=
  ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

example : PublicReligiousOffensePenaltyDutyFulfilled (publicOffenseForBatch007 .original1369 .publiclyPublishedWriting (.insult .religion) true) .original1369 :=
  ⟨⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩,⟨⟨"just penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

example : ¬ OriginalJustPenaltyDutyByCanon1369
    { publicOffenseForBatch007 .original1369 .publicSpectacle .blasphemy true with actualExpressionInListedMedium := fun _ _ _ => False } :=
  fun h => h.1

example : ¬ OriginalJustPenaltyDutyByCanon1369
    { publicOffenseForBatch007 .original1369 .publicAssembly (.incitementToHatred .religion) false with form := .incitementToHatred .church } := by
  intro h
  have wrong : PublicReligiousOffenseForm.incitementToHatred .church = .incitementToHatred .religion := h.2.1.2.2.2
  contradiction

example : ¬ OriginalJustPenaltyDutyByCanon1369 (publicOffenseForBatch007 .revised1368 .publicAssembly .graveInjuryToGoodMorals false) := by
  intro h
  have wrong : PublicReligiousOffenseSourceTrack.original1369 = .revised1368 := h.2.2.1
  contradiction

-- c.1369 revised: same movable or immovable sacred object, actual profanation and duty.
def revised1369ForBatch007 (kind : SacredObjectKindByCanon1369) (profaned imposed : Bool) : ProfanationByCanon1369 :=
  ⟨⟨"offender"⟩,⟨"profanation"⟩,⟨"sacred object"⟩,kind,
    fun object k => object.key = "sacred object" ∧ k = kind,
    fun o d object => profaned = true ∧ o.key = "offender" ∧ d.key = "profanation" ∧ object.key = "sacred object",
    fun o d => o.key = "offender" ∧ d.key = "profanation",
    fun o d p => imposed = true ∧ o.key = "offender" ∧ d.key = "profanation" ∧ p.key = "just penalty"⟩

example : Canon1369JustPenaltyDirective (revised1369ForBatch007 .movable true false) :=
  canon1369_profanation_of_sacred_movable_or_immovable_object_creates_just_penalty_directive _
    ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl⟩

example : Canon1369JustPenaltyDirectiveFulfilled (revised1369ForBatch007 .immovable true true) :=
  ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩,⟨⟨"just penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

example : ¬ Canon1369JustPenaltyDirective (revised1369ForBatch007 .movable false true) :=
  canon1369_nonprofane_conduct_has_no_profanation_penalty_directive _ (fun h => Bool.noConfusion h.1)

example : ¬ Canon1369JustPenaltyDirective
    { revised1369ForBatch007 .immovable true true with object := ⟨"different object"⟩ } := by
  intro h
  have wrong : ("different object" : String) = "sacred object" := h.1.1
  contradiction

example : ¬ Canon1369JustPenaltyDirectiveFulfilled (revised1369ForBatch007 .movable true false) := by
  intro h
  rcases h.2 with ⟨_,imposed⟩
  exact Bool.noConfusion imposed.1

-- c.1370 §1 original: actual violence against pontiff, reserved automatic penalty and separate additional candidate.
def violenceForBatch007 (track : ViolenceSourceTrackByCanon1370) (pontiff force cleric automatic : Bool) : ScopedViolenceCaseByCanon1370 :=
  ⟨⟨"offender"⟩,⟨"victim"⟩,⟨"violence"⟩,
    fun o d v => force = true ∧ o.key = "offender" ∧ d.key = "violence" ∧ v.key = "victim",
    fun v => pontiff = true ∧ v.key = "victim",
    fun _ => False,
    fun o => cleric = true ∧ o.key = "offender",
    fun source o d v => source = track ∧ o.key = "offender" ∧ d.key = "violence" ∧ v.key = "victim",
    fun source effect o d v => automatic = true ∧ source = track ∧ effect = .reservedLataeExcommunication ∧
      o.key = "offender" ∧ d.key = "violence" ∧ v.key = "victim"⟩

def violenceAdditionalForBatch007 (track : ViolenceSourceTrackByCanon1370) (gravity : Bool) : AdditionalPontiffViolencePenaltyByCanon1370p1 :=
  ⟨⟨"dismissal"⟩,.dismissalFromClericalState,
    fun source o d v p k => gravity = true ∧ source = track ∧ o.key = "offender" ∧ d.key = "violence" ∧
      v.key = "victim" ∧ p.key = "dismissal" ∧ k = .dismissalFromClericalState⟩

def original1370ForBatch007 (pontiff force cleric automatic gravity : Bool) : OriginalViolenceCaseByCanon1370 :=
  ⟨violenceForBatch007 .original1983 pontiff force cleric automatic,violenceAdditionalForBatch007 .original1983 gravity,
    ⟨fun _ => False,fun _ => False,fun _ => False,fun _ _ _ _ => False,fun _ _ _ => False⟩⟩

example : OriginalPenaltyByCanon1370 (original1370ForBatch007 true true false true false) .pontiffExcommunication :=
  canon1370p1_1983_pontiff_violence_triggers_reserved_excommunication _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : OriginalAdditionalPenaltyPermittedByCanon1370p1 (original1370ForBatch007 true true true false true) :=
  canon1370p1_1983_cleric_additional_penalty_depends_on_pontiff_offense _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example : ¬ OriginalPenaltyByCanon1370 (original1370ForBatch007 true true true false true) .pontiffExcommunication := by
  intro h
  cases h with
  | pontiffReservedExcommunication automatic => exact Bool.noConfusion automatic.2.1

example : ¬ OriginalAdditionalPenaltyPermittedByCanon1370p1 (original1370ForBatch007 true true true true false) :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ OriginalAdditionalPenaltyPermittedByCanon1370p1 (original1370ForBatch007 true true false true true) :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ OriginalPenaltyByCanon1370
    { original1370ForBatch007 true true true true true with base :=
        { violenceForBatch007 .original1983 true true true true with victim := ⟨"different victim"⟩ } } .pontiffExcommunication := by
  intro h
  cases h with
  | pontiffReservedExcommunication automatic =>
    have wrong : ("different victim" : String) = "victim" := automatic.1.1.2
    contradiction

-- c.1370 §1 revised: no unrelated c.194 office-removal condition; separate additional candidate.
def revised1370ForBatch007 (pontiff force cleric automatic gravity : Bool) : PhysicalViolenceAssessmentByCanon1370 :=
  ⟨violenceForBatch007 .revised2021 pontiff force cleric automatic,violenceAdditionalForBatch007 .revised2021 gravity,
    ⟨fun _ => False,fun _ => False,fun _ => False,fun _ _ _ _ => False,fun _ _ _ => False⟩⟩

example : Canon1370Effects (revised1370ForBatch007 true true false true false) .reservedLataeExcommunication :=
  canon1370p1_force_against_actual_pontiff_with_automatic_conditions_yields_reserved_excommunication _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : Canon1370Effects (revised1370ForBatch007 true true true false true) .furtherPenaltyMayBeAdded :=
  canon1370p1_2021_cleric_additional_penalty_depends_on_delict_gravity _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example : ¬ Canon1370Effects (revised1370ForBatch007 true true true false true) .reservedLataeExcommunication :=
  fun h => Bool.noConfusion h.2.1

example : ¬ Canon1370Effects (revised1370ForBatch007 true true true true false) .furtherPenaltyMayBeAdded :=
  fun h => Bool.noConfusion h.2.2.1

example : ¬ Canon1370Effects (revised1370ForBatch007 false true true true true) .reservedLataeExcommunication :=
  fun h => Bool.noConfusion h.1.1.1

example : ¬ Canon1370Effects
    { revised1370ForBatch007 true true true true true with base := violenceForBatch007 .original1983 true true true true } .reservedLataeExcommunication := by
  intro h
  have wrong : ViolenceSourceTrackByCanon1370.revised2021 = .original1983 := h.1.2.2.1
  contradiction

-- c.1370 §2 original: actual episcopal character and actual force; suspension is additional for cleric.
def episcopalViolenceForBatch007 (track : ViolenceSourceTrackByCanon1370)
    (character force cleric interdict suspension : Bool) : ScopedViolenceCaseByCanon1370 :=
  { violenceForBatch007 track false force cleric false with
    actualVictimPossessesEpiscopalCharacter := fun v => character = true ∧ v.key = "victim"
    reviewedAutomaticPenaltyConditions := fun source effect o d v =>
      ((effect = .lataeInterdict ∧ interdict = true) ∨ (effect = .lataeSuspension ∧ suspension = true)) ∧
      source = track ∧ o.key = "offender" ∧ d.key = "violence" ∧ v.key = "victim" }

def original1370EpiscopalForBatch007 (character force cleric interdict suspension : Bool) : OriginalViolenceCaseByCanon1370 :=
  { original1370ForBatch007 false force cleric false false with
    base := episcopalViolenceForBatch007 .original1983 character force cleric interdict suspension }

example : OriginalPenaltyByCanon1370 (original1370EpiscopalForBatch007 true true false true true) .bishopInterdict :=
  canon1370p2_1983_episcopal_character_violence_with_automatic_conditions_triggers_interdict _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨Or.inl ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

example : OriginalPenaltyByCanon1370 (original1370EpiscopalForBatch007 true true true true true) .bishopInterdict ∧
    OriginalPenaltyByCanon1370 (original1370EpiscopalForBatch007 true true true true true) .bishopClericSuspension :=
  canon1370p2_1983_bishop_violence_triggers_interdict_and_cleric_suspension _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩
    ⟨Or.inl ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ ⟨Or.inr ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

example : ¬ OriginalPenaltyByCanon1370 (original1370EpiscopalForBatch007 false true true true true) .bishopInterdict := by
  intro h
  cases h with
  | bishopAutomaticInterdict actual => exact Bool.noConfusion actual.1.1.1

example : ¬ OriginalPenaltyByCanon1370 (original1370EpiscopalForBatch007 true true false true true) .bishopClericSuspension := by
  intro h
  cases h with
  | bishopClericAutomaticSuspension actual => exact Bool.noConfusion actual.2.1.1

example : ¬ OriginalPenaltyByCanon1370 (original1370EpiscopalForBatch007 true true true true false) .bishopClericSuspension := by
  intro h
  cases h with
  | bishopClericAutomaticSuspension actual =>
    rcases actual.2.2.1 with interdict | suspension
    · have wrong : Canon1370Effect.lataeSuspension = .lataeInterdict := interdict.1
      contradiction
    · exact Bool.noConfusion suspension.2

-- c.1370 §2 revised: actual episcopal character independent of office label, separate automatic scopes.
def revised1370EpiscopalForBatch007 (character force cleric interdict suspension : Bool) : PhysicalViolenceAssessmentByCanon1370 :=
  { revised1370ForBatch007 false force cleric false false with
    base := episcopalViolenceForBatch007 .revised2021 character force cleric interdict suspension }

example : Canon1370Effects (revised1370EpiscopalForBatch007 true true false true false) .lataeInterdict :=
  canon1370p2_2021_episcopal_character_violence_with_automatic_conditions_triggers_interdict _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨Or.inl ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

example : Canon1370Effects (revised1370EpiscopalForBatch007 true true true true true) .lataeInterdict ∧
    Canon1370Effects (revised1370EpiscopalForBatch007 true true true true true) .lataeSuspension :=
  canon1370p2_force_against_bishop_gives_interdict_and_clerical_suspension _
    ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩ ⟨rfl,rfl⟩
    ⟨Or.inl ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ ⟨Or.inr ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

example : ¬ Canon1370Effects (revised1370EpiscopalForBatch007 false true true true true) .lataeInterdict :=
  fun h => Bool.noConfusion h.1.1.1

example : ¬ Canon1370Effects (revised1370EpiscopalForBatch007 true true false true true) .lataeSuspension :=
  fun h => Bool.noConfusion h.2.1.1

example : ¬ Canon1370Effects (revised1370EpiscopalForBatch007 true true true true false) .lataeSuspension := by
  intro h
  rcases h.2.2.1 with interdict | suspension
  · have wrong : Canon1370Effect.lataeSuspension = .lataeInterdict := interdict.1
    contradiction
  · exact Bool.noConfusion suspension.2

example : ¬ Canon1370Effects
    { revised1370EpiscopalForBatch007 true true true true true with base := episcopalViolenceForBatch007 .original1983 true true true true true } .lataeInterdict := by
  intro h
  have wrong : ViolenceSourceTrackByCanon1370.revised2021 = .original1983 := h.1.2.2.1
  contradiction

-- c.1370 §3 original: cleric or religious, actual violence from one of four contempt grounds.
def contemptForBatch007 (cleric religious faithful contempt imposed : Bool) (target : EcclesialContemptTargetByCanon1370p3) : ContemptViolenceReviewByCanon1370p3 :=
  ⟨fun v => cleric = true ∧ v.key = "victim",
    fun v => religious = true ∧ v.key = "victim",
    fun v => faithful = true ∧ v.key = "victim",
    fun o d v t => contempt = true ∧ o.key = "offender" ∧ d.key = "violence" ∧ v.key = "victim" ∧ t = target,
    fun o d p => imposed = true ∧ o.key = "offender" ∧ d.key = "violence" ∧ p.key = "just penalty"⟩

def original1370ContemptForBatch007 (cleric religious faithful contempt imposed : Bool) (target : EcclesialContemptTargetByCanon1370p3) : OriginalViolenceCaseByCanon1370 :=
  { original1370ForBatch007 false true false false false with contemptReview := contemptForBatch007 cleric religious faithful contempt imposed target }

example : OriginalPenaltyByCanon1370 (original1370ContemptForBatch007 true false false true false .faith) .otherJustPenalty :=
  canon1370p3_1983_cleric_or_religious_violence_needs_contempt_ground _
    (Or.inl ⟨rfl,rfl⟩) ⟨rfl,rfl,rfl,rfl⟩ ⟨.faith,rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩

example : OriginalPenaltyByCanon1370 (original1370ContemptForBatch007 false true false true false .ecclesiasticalMinistry) .otherJustPenalty :=
  canon1370p3_1983_cleric_or_religious_violence_needs_contempt_ground _
    (Or.inr ⟨rfl,rfl⟩) ⟨rfl,rfl,rfl,rfl⟩ ⟨.ecclesiasticalMinistry,rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩

example : ¬ OriginalPenaltyByCanon1370 (original1370ContemptForBatch007 false false true true false .church) .otherJustPenalty := by
  intro h
  cases h with
  | otherJustPenalty scope =>
    rcases scope.1 with cleric | religious | faithful
    · exact Bool.noConfusion cleric.1
    · exact Bool.noConfusion religious.1
    · have wrong : ViolenceSourceTrackByCanon1370.original1983 = .revised2021 := faithful.1
      contradiction

example : ¬ OriginalPenaltyByCanon1370 (original1370ContemptForBatch007 true false false false true .church) .otherJustPenalty := by
  intro h
  cases h with
  | otherJustPenalty scope =>
    rcases scope.2.2.1 with ⟨_, motive⟩
    exact Bool.noConfusion motive.1

example : ContemptViolencePenaltyDutyFulfilledByCanon1370p3
    (original1370ContemptForBatch007 false true false true true .ecclesiasticalPower).base
    (original1370ContemptForBatch007 false true false true true .ecclesiasticalPower).contemptReview .original1983 :=
  ⟨⟨Or.inr (Or.inl ⟨rfl,rfl⟩),⟨rfl,rfl,rfl,rfl⟩,⟨.ecclesiasticalPower,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,
    ⟨⟨"just penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

-- c.1370 §3 revised: other faithful additional target, same offense and motive.
def revised1370ContemptForBatch007 (cleric religious faithful contempt imposed : Bool) (target : EcclesialContemptTargetByCanon1370p3) : PhysicalViolenceAssessmentByCanon1370 :=
  { revised1370ForBatch007 false true false false false with contemptReview := contemptForBatch007 cleric religious faithful contempt imposed target }

example : Canon1370Effects (revised1370ContemptForBatch007 false false true true false .church) .justPenalty :=
  canon1370p3_2021_protected_victim_violence_from_ecclesial_contempt_requires_just_penalty _
    (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) ⟨rfl,rfl,rfl,rfl⟩ ⟨.church,rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩

example : Canon1370Effects (revised1370ContemptForBatch007 true false false true false .faith) .justPenalty :=
  ⟨Or.inl ⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨.faith,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : Canon1370Effects (revised1370ContemptForBatch007 false true false true false .ecclesiasticalPower) .justPenalty :=
  ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),⟨rfl,rfl,rfl,rfl⟩,⟨.ecclesiasticalPower,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

example : ¬ Canon1370Effects (revised1370ContemptForBatch007 false false true false false .church) .justPenalty :=
  canon1370p3_force_without_ecclesial_contempt_motive_yields_no_rule_effect _ (fun ⟨_,motive⟩ => Bool.noConfusion motive.1)

example : ¬ Canon1370Effects (revised1370ContemptForBatch007 false false false true true .faith) .justPenalty := by
  intro h
  rcases h.1 with cleric | religious | faithful
  · exact Bool.noConfusion cleric.1
  · exact Bool.noConfusion religious.1
  · exact Bool.noConfusion faithful.2.1

example : ContemptViolencePenaltyDutyFulfilledByCanon1370p3
    (revised1370ContemptForBatch007 false false true true true .ecclesiasticalMinistry).base
    (revised1370ContemptForBatch007 false false true true true .ecclesiasticalMinistry).contemptReview .revised2021 :=
  ⟨⟨Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),⟨rfl,rfl,rfl,rfl⟩,⟨.ecclesiasticalMinistry,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,
    ⟨⟨"just penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

example : Canon1370Effects (revised1370ForBatch007 true true false true false) .reservedLataeExcommunication ∧
    ¬ Canon1370Effects (revised1370ForBatch007 true true false true false) .justPenalty :=
  ⟨⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,
    canon1370p3_force_without_ecclesial_contempt_motive_yields_no_rule_effect _ (fun ⟨_,motive⟩ => motive)⟩

-- c.1371 original heading: either listed branch carries a just-penalty duty.
def original1371HeadingForBatch007 (kind : OriginalDisobedienceOffenseByCanon1371)
    (doctrine command reviewed imposed : Bool) : OriginalDisobedienceCaseByCanon1371 :=
  ⟨⟨"offender"⟩,⟨"doctrine offense"⟩,
    fun o d => reviewed = true ∧ o.key = "offender" ∧ d.key = "doctrine offense",
    fun o d p => imposed = true ∧ o.key = "offender" ∧ d.key = "doctrine offense" ∧ p.key = "just penalty",
    kind,revised1365ForBatch007 .condemnedByRomanPontiffOrEcumenicalCouncil doctrine false doctrine false,
    ⟨⟨"offender"⟩,⟨"doctrine offense"⟩,⟨"directive"⟩,.physical ⟨"ordinary"⟩,.ordinary,.command,⟨"warning"⟩,⟨10⟩,⟨11⟩,
     fun _ _ _ _ _ => command = true,fun _ _ _ => command = true,fun _ _ _ _ _ => command = true,
     fun _ _ _ _ _ => command = true,fun track _ _ _ => track = .original1983 ∧ command = true⟩⟩

example : OriginalJustPenaltyDutyByCanon1371 (original1371HeadingForBatch007 .unretractedCondemnedDoctrine true false true false) :=
  canon1371main_1983_each_named_case_has_just_penalty_route _ (Or.inl ⟨rfl,rfl,rfl,by decide,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,c1365NoRetractionForBatch007 _ _ _⟩) ⟨rfl,rfl,rfl⟩

example : OriginalJustPenaltyDutyFulfilledByCanon1371 (original1371HeadingForBatch007 .persistentDisobedienceAfterWarning false true true true) :=
  ⟨canon1371main_1983_each_named_case_has_just_penalty_route _ (Or.inr ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,by decide⟩,⟨rfl,rfl⟩⟩) ⟨rfl,rfl,rfl⟩,
    ⟨⟨"just penalty"⟩,rfl,rfl,rfl,rfl⟩⟩

example : ¬ OriginalJustPenaltyDutyByCanon1371 (original1371HeadingForBatch007 .unretractedCondemnedDoctrine true false false true) := by
  intro h
  cases h with
  | doctrine _ _ reviewed => exact Bool.noConfusion reviewed.1
  | disobedience _ _ reviewed => exact Bool.noConfusion reviewed.1

example : ¬ OriginalJustPenaltyDutyFulfilledByCanon1371 (original1371HeadingForBatch007 .persistentDisobedienceAfterWarning false true true false) := by
  intro h
  rcases h.2 with ⟨_,imposed⟩
  exact Bool.noConfusion imposed.1

-- c.1371 original n1: source-specific exclusion of the later c.750 §2 branch.
def original1371DoctrineForBatch007 (category : Canon1365DoctrineCategory) (teach reject outside retract : Bool) : OriginalDisobedienceCaseByCanon1371 :=
  { original1371HeadingForBatch007 .unretractedCondemnedDoctrine true false true false with
    doctrineReview := revised1365ForBatch007 category teach reject outside retract }

example : OriginalJustPenaltyDutyByCanon1371
    (original1371DoctrineForBatch007 .condemnedByRomanPontiffOrEcumenicalCouncil true false true false) :=
  canon1371i1_1983_unretracted_admonished_doctrine_requires_just_penalty _ rfl
    ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,c1365NoRetractionForBatch007 _ _ _⟩
    ⟨rfl,rfl,rfl⟩

example : OriginalJustPenaltyDutyByCanon1371
    (original1371DoctrineForBatch007 .doctrineOfCanon752 false true true false) :=
  canon1371i1_1983_unretracted_admonished_doctrine_requires_just_penalty _ rfl
    ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,c1365NoRetractionForBatch007 _ _ _⟩
    ⟨rfl,rfl,rfl⟩

example : ¬ OriginalJustPenaltyDutyByCanon1371
    (original1371DoctrineForBatch007 .doctrineOfCanon750p2 false true true false) := by
  intro h
  cases h with
  | doctrine _ scope _ => exact scope.2.2.1 rfl
  | disobedience kind _ _ => contradiction

example : ¬ OriginalDoctrineOffenseByCanon1371i1 (original1371DoctrineForBatch007 .doctrineOfCanon752 false false true false) :=
  fun h => Bool.noConfusion h.2.2.2.2.1.2.1

example : ¬ OriginalDoctrineOffenseByCanon1371i1 (original1371DoctrineForBatch007 .doctrineOfCanon752 false true false false) :=
  fun h => Bool.noConfusion h.2.2.2.1.1

example : ¬ OriginalDoctrineOffenseByCanon1371i1 (original1371DoctrineForBatch007 .doctrineOfCanon752 false true true true) := by
  intro h
  rcases h.2.2.2.2.2 with ⟨_,_,_,warning,_,noRetraction⟩
  exact noRetraction ⟨rfl,rfl,rfl,rfl,warning.2.1⟩

example : ¬ OriginalDoctrineOffenseByCanon1371i1
    { original1371DoctrineForBatch007 .doctrineOfCanon752 false true true false with delict := ⟨"other delict"⟩ } := by
  intro h
  have wrong : ("doctrine offense" : String) = "other delict" := congrArg CanonLaw.Ontology.EventId.key h.2.1
  contradiction

end ComprehensiveSemantic.Worker3
