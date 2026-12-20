import CanonLaw.Stage4.PriorLawContinuity
import CanonLaw.Core.Coherence

/-! Cc.5–6, local witness in
`data/processed/reconciled-candidate-inventory.json`. These are effects of
the identified original Code transition. No current law-in-force conclusion
is drawn from the historical classification alone. -/
namespace CanonLaw.Stage4.CodeTransition

open CanonLaw.Ontology

structure CustomId where key : String deriving DecidableEq, Repr

inductive CustomRelation where | contrary | beyondLaw deriving DecidableEq
inductive CustomReach where | universal | particular deriving DecidableEq

structure CustomTransitionCase where
  custom : CustomId
  code : CodeId
  transitionAt : Instant
  codeEffectiveAt : CodeId → Instant → Prop
  actualTransition : codeEffectiveAt code transitionAt
  relation : CustomRelation
  reach : CustomReach
  inForceBefore : CustomId → Instant → Prop
  priorForce : inForceBefore custom transitionAt
  expresslyReprobated : CodeId → CustomId → Prop
  expressCodeException : VersionId → CustomId → Prop
  selectedException : Option VersionId
  exceptionSurveyComplete : Prop
  centenary : CustomId → Prop
  immemorial : CustomId → Prop
  ordinary : SubjectId
  competentOrdinary : SubjectId → CustomId → Prop
  judgesCannotRemoveDueToCircumstances : SubjectId → CustomId → Prop

/-- An express Code exception prevents automatic suppression by the
    residual contrary-custom route; its own terms determine the consequence. -/
def HasExpressExceptionByCanon5p1 (c : CustomTransitionCase) : Prop :=
  ∃ exception, c.expressCodeException exception c.custom

/-- Tolerance is a possibility for non-reprobated, contrary, centenary or
    immemorial customs with the required judgment. Reprobation precludes it. -/
def TolerableContraryCustomByCanon5p1
    (c : CustomTransitionCase) : Prop :=
  c.relation = .contrary ∧
    ¬ c.expresslyReprobated c.code c.custom ∧
    (c.centenary c.custom ∨ c.immemorial c.custom) ∧
    c.competentOrdinary c.ordinary c.custom ∧
    c.judgesCannotRemoveDueToCircumstances c.ordinary c.custom

inductive SuppressedByCanon5p1 (c : CustomTransitionCase) : Prop where
  | reprobated : c.relation = .contrary →
      c.expresslyReprobated c.code c.custom →
      SuppressedByCanon5p1 c
  | otherContrary : c.relation = .contrary →
      ¬ c.expresslyReprobated c.code c.custom →
      c.exceptionSurveyComplete →
      ¬ HasExpressExceptionByCanon5p1 c →
      ¬ TolerableContraryCustomByCanon5p1 c →
      SuppressedByCanon5p1 c

inductive NoRevivalByCanon5p1 (c : CustomTransitionCase) : Prop where
  | reprobated : c.relation = .contrary →
      c.expresslyReprobated c.code c.custom →
      NoRevivalByCanon5p1 c

theorem express_reprobation_suppresses_and_bars_revival
    (c : CustomTransitionCase)
    (contrary : c.relation = .contrary)
    (reprobated : c.expresslyReprobated c.code c.custom) :
    SuppressedByCanon5p1 c ∧ NoRevivalByCanon5p1 c :=
  ⟨.reprobated contrary reprobated, .reprobated contrary reprobated⟩

theorem centenary_custom_needs_ordinary_judgment_for_tolerance
    (c : CustomTransitionCase)
    (_noExpress : c.selectedException = none)
    (noJudgment : ¬ c.judgesCannotRemoveDueToCircumstances
      c.ordinary c.custom) :
    ¬ TolerableContraryCustomByCanon5p1 c := by
  intro tolerated
  exact noJudgment tolerated.2.2.2.2

theorem reprobated_custom_cannot_be_tolerated (c : CustomTransitionCase)
    (reprobated : c.expresslyReprobated c.code c.custom) :
    ¬ TolerableContraryCustomByCanon5p1 c := by
  intro tolerated
  exact tolerated.2.1 reprobated

theorem express_exception_prevents_residual_suppression
    (c : CustomTransitionCase)
    (notReprobated : ¬ c.expresslyReprobated c.code c.custom)
    (excepted : HasExpressExceptionByCanon5p1 c) :
    ¬ SuppressedByCanon5p1 c := by
  intro suppressed
  cases suppressed with
  | reprobated _ rep => exact notReprobated rep
  | otherContrary _ _ _ noExcept _ => exact noExcept excepted

inductive PreservedByCanon5p2 (c : CustomTransitionCase) : Prop where
  | beyond : c.relation = .beyondLaw → PreservedByCanon5p2 c

theorem prior_beyond_law_custom_is_preserved
    (c : CustomTransitionCase)
    (beyond : c.relation = .beyondLaw) :
    PreservedByCanon5p2 c := .beyond beyond

theorem contrary_custom_cannot_use_beyond_law_preservation
    (c : CustomTransitionCase)
    (contrary : c.relation = .contrary) :
    ¬ PreservedByCanon5p2 c := by
  intro preserved
  cases preserved with
  | beyond beyond => rw [contrary] at beyond; cases beyond

structure AbrogationCase where
  oldLaw : InstrumentId
  oldVersion : VersionId
  code1983 : CodeId
  effectiveAt : Instant
  codeEffectiveAt : CodeId → Instant → Prop
  actualTransition : codeEffectiveAt code1983 effectiveAt
  isCode1917 : InstrumentId → Prop
  universalLaw : VersionId → Prop
  particularLaw : VersionId → Prop
  penalLaw : VersionId → Prop
  universalDisciplinary : VersionId → Prop
  wasInForceBefore : InstrumentId → Instant → Prop
  priorForce : wasInForceBefore oldLaw effectiveAt
  identifiesCode1917 : InstrumentId → Prop
  contraryToCode : VersionId → CodeId → Prop
  expresslyExceptsParticular : VersionId → VersionId → Prop
  exceptionProvision : Option VersionId
  exceptionSurveyComplete : Prop
  issuedByApostolicSee : InstrumentId → Prop
  receivedInCode : VersionId → CodeId → Prop
  completelyReordersMatter : CodeId → VersionId → Prop

def AbrogationCase.containedInCode (c : AbrogationCase)
    (version : VersionId) (code : CodeId) : Prop :=
  c.receivedInCode version code

def ContraryParticularByCanon6n2 (c : AbrogationCase) : Prop :=
  c.particularLaw c.oldVersion ∧
  c.contraryToCode c.oldVersion c.code1983 ∧
  c.exceptionSurveyComplete ∧
  (∀ exception, ¬ c.expresslyExceptsParticular exception c.oldVersion)

def ApostolicPenalByCanon6n3 (c : AbrogationCase) : Prop :=
  (c.universalLaw c.oldVersion ∨ c.particularLaw c.oldVersion) ∧
  c.penalLaw c.oldVersion ∧ c.issuedByApostolicSee c.oldLaw ∧
  ¬ c.containedInCode c.oldVersion c.code1983

inductive AbrogatedByCanon6p1 (c : AbrogationCase) : Prop where
  | code1917 : c.isCode1917 c.oldLaw →
      c.identifiesCode1917 c.oldLaw → AbrogatedByCanon6p1 c
  | contraryUniversal : c.universalLaw c.oldVersion →
      c.contraryToCode c.oldVersion c.code1983 → AbrogatedByCanon6p1 c
  | contraryParticular : ContraryParticularByCanon6n2 c → AbrogatedByCanon6p1 c
  | apostolicPenal : ApostolicPenalByCanon6n3 c → AbrogatedByCanon6p1 c
  | universalDisciplinary :
      c.universalLaw c.oldVersion → c.universalDisciplinary c.oldVersion →
      c.completelyReordersMatter c.code1983 c.oldVersion →
      AbrogatedByCanon6p1 c

theorem original_1917_code_is_abrogated_at_transition
    (c : AbrogationCase)
    (kind : c.isCode1917 c.oldLaw)
    (identity : c.identifiesCode1917 c.oldLaw) :
    AbrogatedByCanon6p1 c := .code1917 kind identity

theorem contrary_universal_law_is_abrogated_at_transition
    (c : AbrogationCase)
    (universal : c.universalLaw c.oldVersion)
    (contrary : c.contraryToCode c.oldVersion c.code1983) :
    AbrogatedByCanon6p1 c := .contraryUniversal universal contrary

theorem contrary_particular_law_without_identified_exception_is_abrogated
    (c : AbrogationCase)
    (particular : ContraryParticularByCanon6n2 c) :
    AbrogatedByCanon6p1 c := .contraryParticular particular

theorem apostolic_penal_law_not_contained_in_code_is_abrogated
    (c : AbrogationCase)
    (penal : ApostolicPenalByCanon6n3 c) :
    AbrogatedByCanon6p1 c := .apostolicPenal penal

theorem wholly_reordered_universal_disciplinary_law_is_abrogated
    (c : AbrogationCase)
    (universal : c.universalLaw c.oldVersion)
    (disciplinary : c.universalDisciplinary c.oldVersion)
    (reordered : c.completelyReordersMatter c.code1983 c.oldVersion) :
    AbrogatedByCanon6p1 c := .universalDisciplinary universal disciplinary reordered

theorem expressly_excepted_particular_law_avoids_canon6_contrary_route
    (c : AbrogationCase) (exception : VersionId)
    (_selected : c.exceptionProvision = some exception)
    (excepted : c.expresslyExceptsParticular exception c.oldVersion) :
    ¬ ContraryParticularByCanon6n2 c := by
  intro ⟨_, _, _, noException⟩
  exact noException exception excepted

/-- An express exception bars this route even if a separate selection field
    has omitted the witness. -/
theorem any_express_exception_blocks_particular_abrogation
    (c : AbrogationCase) (exception : VersionId)
    (excepted : c.expresslyExceptsParticular exception c.oldVersion) :
    ¬ ContraryParticularByCanon6n2 c := by
  intro contrary
  exact contrary.2.2.2 exception excepted

theorem contained_penal_law_avoids_canon6_penal_abrogation_route
    (c : AbrogationCase)
    (contained : c.containedInCode c.oldVersion c.code1983) :
    ¬ ApostolicPenalByCanon6n3 c := by
  intro ⟨_, _, _, notContained⟩
  exact notContained contained

structure TraditionAssessmentCase where
  canon : VersionId
  formerLaw : VersionId
  repeatsFormerLaw : VersionId → VersionId → Prop
  canonicalTradition : InstrumentId
  traditionRelevantTo : InstrumentId → VersionId → Prop
  assessment : ActId
  assessesCanon : ActId → VersionId → Prop
  identifiedAssessment : assessesCanon assessment canon
  considersTradition : ActId → InstrumentId → Prop

def TraditionDutyByCanon6p2 (c : TraditionAssessmentCase) : Prop :=
  c.repeatsFormerLaw c.canon c.formerLaw →
    c.traditionRelevantTo c.canonicalTradition c.formerLaw →
    c.considersTradition c.assessment c.canonicalTradition

theorem repeated_former_law_requires_relevant_tradition_in_assessment
    (c : TraditionAssessmentCase)
    (repeats : c.repeatsFormerLaw c.canon c.formerLaw)
    (relevant : c.traditionRelevantTo c.canonicalTradition c.formerLaw)
    (compliant : TraditionDutyByCanon6p2 c) :
    c.considersTradition c.assessment c.canonicalTradition :=
  compliant repeats relevant

end CanonLaw.Stage4.CodeTransition
