import CanonLaw.Stage4.TemporalLawNorms

/-! C.16 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. Authentic issuer,
promulgated law-form interpretation, declarative retroactivity, and a
particular judgment or administrative interpretation are distinct. The
meaning classification is an identified interpretive premise. -/
namespace CanonLaw.Stage4.AuthenticInterpretation

open CanonLaw.Ontology
open CanonLaw.Stage4.TemporalLawNorms

structure AuthenticInterpretationCase where
  law : VersionId
  issuer : SubjectId
  interpretation : ActId
  legislatorOf : SubjectId → VersionId → Prop
  entrustedBy : SubjectId → SubjectId → VersionId → Prop
  interprets : ActId → VersionId → Prop
  identifiedInterpretation : interprets interpretation law

inductive AuthenticByCanon16p1
    (c : AuthenticInterpretationCase) : Prop where
  | legislator : c.legislatorOf c.issuer c.law →
      AuthenticByCanon16p1 c
  | entrusted (legislator : SubjectId) :
      c.legislatorOf legislator c.law →
      c.entrustedBy legislator c.issuer c.law →
      AuthenticByCanon16p1 c

theorem legislator_issues_authentic_interpretation
    (c : AuthenticInterpretationCase)
    (legislator : c.legislatorOf c.issuer c.law) :
    AuthenticByCanon16p1 c := .legislator legislator

theorem entrusted_interpreter_issues_authentic_interpretation
    (c : AuthenticInterpretationCase) (legislator : SubjectId)
    (authority : c.legislatorOf legislator c.law)
    (entrusted : c.entrustedBy legislator c.issuer c.law) :
    AuthenticByCanon16p1 c := .entrusted legislator authority entrusted

theorem interpreter_without_legislative_or_entrusted_power_is_not_authentic
    (c : AuthenticInterpretationCase)
    (notLegislator : ¬ c.legislatorOf c.issuer c.law)
    (noEntrustment : ∀ legislator,
      c.legislatorOf legislator c.law →
        ¬ c.entrustedBy legislator c.issuer c.law) :
    ¬ AuthenticByCanon16p1 c := by
  intro authentic
  cases authentic with
  | legislator authority => exact notLegislator authority
  | entrusted legislator authority grant =>
    exact noEntrustment legislator authority grant

inductive InterpretationKind where
  | declaresCertain | restricts | extends | explainsDoubt
  deriving DecidableEq

structure LawFormInterpretation where
  base : AuthenticInterpretationCase
  version : VersionId
  promulgation : PromulgationContext
  issuedAsLaw : ActId → VersionId → Prop
  lawForm : issuedAsLaw base.interpretation version
  promulgatedAt : Instant
  actualPromulgation : PromulgatedAt promulgation version promulgatedAt
  originalAppliesAt : VersionId → Instant → Prop
  kind : InterpretationKind

def LawForceByCanon16p2 (c : LawFormInterpretation) : Prop :=
  AuthenticByCanon16p1 c.base ∧
  PromulgatedAt c.promulgation c.version c.promulgatedAt

def InterpretationAppliesByCanon16p2
    (c : LawFormInterpretation) (time : Instant) : Prop :=
  LawForceByCanon16p2 c ∧
  c.originalAppliesAt c.base.law time ∧
  (c.kind = .declaresCertain ∨ c.promulgatedAt.tick ≤ time.tick)

theorem declaration_of_certain_words_applies_to_earlier_law_time
    (c : LawFormInterpretation)
    (authentic : AuthenticByCanon16p1 c.base)
    (certain : c.kind = .declaresCertain)
    (time : Instant)
    (original : c.originalAppliesAt c.base.law time) :
    InterpretationAppliesByCanon16p2 c time :=
  ⟨⟨authentic, c.actualPromulgation⟩, original, Or.inl certain⟩

theorem restrictive_reading_does_not_apply_before_promulgation
    (c : LawFormInterpretation)
    (restrictive : c.kind = .restricts)
    (time : Instant) (earlier : time.tick < c.promulgatedAt.tick) :
    ¬ InterpretationAppliesByCanon16p2 c time := by
  intro applies
  rcases applies.2.2 with certain | later
  · rw [restrictive] at certain
    cases certain
  · exact (Nat.not_le_of_gt earlier) later

inductive ParticularForm where | judicialSentence | administrativeAct
  deriving DecidableEq

structure ParticularInterpretation where
  base : AuthenticInterpretationCase
  form : ParticularForm
  person : SubjectId
  matter : String
  addressedTo : ActId → SubjectId → Prop
  identifiedPerson : addressedTo base.interpretation person
  addressedOnlyTo : ∀ p, addressedTo base.interpretation p → p = person
  concernsMatter : ActId → String → Prop
  identifiedMatter : concernsMatter base.interpretation matter
  concernsOnlyMatter : ∀ m, concernsMatter base.interpretation m → m = matter

def BindsByCanon16p3 (c : ParticularInterpretation)
    (person : SubjectId) (matter : String) : Prop :=
  AuthenticByCanon16p1 c.base ∧
  c.addressedTo c.base.interpretation person ∧
  c.concernsMatter c.base.interpretation matter

theorem particular_interpretation_cannot_bind_unaddressed_person
    (c : ParticularInterpretation) (person : SubjectId)
    (matter : String)
    (unaddressed : ¬ c.addressedTo c.base.interpretation person) :
    ¬ BindsByCanon16p3 c person matter :=
  fun bound => unaddressed bound.2.1

theorem particular_interpretation_has_no_general_personal_scope
    (c : ParticularInterpretation) (person : SubjectId) (matter : String)
    (bound : BindsByCanon16p3 c person matter) :
    person = c.person ∧ matter = c.matter :=
  ⟨c.addressedOnlyTo person bound.2.1,
    c.concernsOnlyMatter matter bound.2.2⟩

end CanonLaw.Stage4.AuthenticInterpretation
