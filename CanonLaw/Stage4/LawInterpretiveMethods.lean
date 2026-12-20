import CanonLaw.Stage4.AuthenticInterpretation

/-! Cc.17–19, local witnesses in
`data/processed/reconciled-candidate-inventory.json`. A proposed reading,
its textual and contextual basis, identified parallel places, and the
materials used for a nonpenal lacuna are kept explicit. These conditions
do not certify that a particular proposed reading is legally correct. -/
namespace CanonLaw.Stage4.LawInterpretiveMethods

open CanonLaw.Ontology

structure ReadingId where key : String deriving DecidableEq, Repr

structure Canon17Case where
  law : VersionId
  reading : ReadingId
  text : String
  context : String
  properMeaning : VersionId → ReadingId → String → String → Prop
  meaningDoubtful : VersionId → ReadingId → Prop
  meaningObscure : VersionId → ReadingId → Prop
  parallelPlaces : List VersionId
  relevantParallel : VersionId → VersionId → Prop
  completeParallelList : ∀ parallel,
    relevantParallel law parallel ↔ parallel ∈ parallelPlaces
  consultedParallel : ReadingId → VersionId → Prop
  consideredPurpose : ReadingId → VersionId → Prop
  consideredCircumstances : ReadingId → VersionId → Prop
  consideredLegislatorMind : ReadingId → VersionId → Prop

/-- The pinned Latin dubia et obscura uses conjunction, matching the
Vatican English witness. The separately identified professional English
translation uses a disjunction, which is preserved as source metadata. -/
def Canon17Case.doubtfulAndObscure (c : Canon17Case)
    (law : VersionId) (reading : ReadingId) : Prop :=
  c.meaningDoubtful law reading ∧ c.meaningObscure law reading

def InterpretedByCanon17 (c : Canon17Case) : Prop :=
  c.properMeaning c.law c.reading c.text c.context ∧
  (c.doubtfulAndObscure c.law c.reading →
    (∀ parallel, parallel ∈ c.parallelPlaces →
      c.consultedParallel c.reading parallel) ∧
    c.consideredPurpose c.reading c.law ∧
    c.consideredCircumstances c.reading c.law ∧
    c.consideredLegislatorMind c.reading c.law)

theorem obscure_reading_must_consult_each_identified_parallel
    (c : Canon17Case)
    (obscure : c.doubtfulAndObscure c.law c.reading)
    (method : InterpretedByCanon17 c)
    (parallel : VersionId) (relevant : c.relevantParallel c.law parallel) :
    c.consultedParallel c.reading parallel :=
  (method.2 obscure).1 parallel ((c.completeParallelList parallel).1 relevant)

structure Canon18Case where
  law : VersionId
  establishesPenalty : VersionId → Prop
  restrictsFreeExerciseOfRights : VersionId → Prop
  exceptionFromLaw : VersionId → Prop

def Canon18Case.penal (c : Canon18Case) (law : VersionId) : Prop :=
  c.establishesPenalty law

inductive StrictByCanon18 (c : Canon18Case) : Prop where
  | penal : c.penal c.law → StrictByCanon18 c
  | restrictedRights : c.restrictsFreeExerciseOfRights c.law →
      StrictByCanon18 c
  | legalException : c.exceptionFromLaw c.law → StrictByCanon18 c

theorem law_restricting_free_exercise_of_rights_is_strict
    (c : Canon18Case)
    (restriction : c.restrictsFreeExerciseOfRights c.law) :
    StrictByCanon18 c := .restrictedRights restriction

structure LacunaCase where
  matter : String
  proposedResolution : String
  customCovers : String → Prop
  expressUniversalLaw : VersionId → String → Prop
  expressParticularLaw : VersionId → String → Prop
  penal : String → Prop
  similarLaws : List VersionId
  relevantSimilarLaw : VersionId → String → Prop
  completeSimilarLawList : ∀ law,
    relevantSimilarLaw law matter ↔ law ∈ similarLaws
  consideredSimilarLaw : String → VersionId → Prop
  consideredGeneralPrinciples : String → Prop
  appliedCanonicalEquity : String → Prop
  consideredCurialJurisprudence : String → Prop
  consideredCurialPractice : String → Prop
  consideredCommonConstantLearnedOpinion : String → Prop

def LacunaByCanon19 (c : LacunaCase) : Prop :=
  ¬ c.customCovers c.matter ∧
  (∀ law, ¬ c.expressUniversalLaw law c.matter ∧
    ¬ c.expressParticularLaw law c.matter) ∧
  ¬ c.penal c.matter

def ResolutionMethodByCanon19 (c : LacunaCase) : Prop :=
  LacunaByCanon19 c ∧
  (∀ law, law ∈ c.similarLaws →
    c.consideredSimilarLaw c.proposedResolution law) ∧
  c.consideredGeneralPrinciples c.proposedResolution ∧
  c.appliedCanonicalEquity c.proposedResolution ∧
  c.consideredCurialJurisprudence c.proposedResolution ∧
  c.consideredCurialPractice c.proposedResolution ∧
  c.consideredCommonConstantLearnedOpinion c.proposedResolution

theorem penal_case_cannot_use_canon19_lacuna_route
    (c : LacunaCase) (penal : c.penal c.matter) :
    ¬ ResolutionMethodByCanon19 c :=
  fun method => method.1.2.2 penal

theorem omitted_similar_law_violates_canon19_method
    (c : LacunaCase) (law : VersionId)
    (similar : law ∈ c.similarLaws)
    (omitted : ¬ c.consideredSimilarLaw c.proposedResolution law) :
    ¬ ResolutionMethodByCanon19 c :=
  fun method => omitted (method.2.1 law similar)

theorem omitted_relevant_similar_law_violates_canon19_method
    (c : LacunaCase) (law : VersionId)
    (relevant : c.relevantSimilarLaw law c.matter)
    (omitted : ¬ c.consideredSimilarLaw c.proposedResolution law) :
    ¬ ResolutionMethodByCanon19 c :=
  omitted_similar_law_violates_canon19_method c law
    ((c.completeSimilarLawList law).1 relevant) omitted

end CanonLaw.Stage4.LawInterpretiveMethods
