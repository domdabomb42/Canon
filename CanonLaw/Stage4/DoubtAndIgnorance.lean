import CanonLaw.Stage4.ExpressInvalidity
import CanonLaw.Stage4.OrdinaryRoles

/-! Cc.14–15, local witnesses in
`data/processed/reconciled-candidate-inventory.json`. Doubt, ignorance,
error and rebuttal are accepted contextual classifications, not conclusions
from raw evidence or a missing report. The underlying legal effect of a law
is supplied separately from a person's knowledge of it. -/
namespace CanonLaw.Stage4.DoubtAndIgnorance

open CanonLaw.Ontology

inductive Canon14InvalidityReading where
  | nonobligationOnly
  | invalidatingEffectSuspended
  deriving DecidableEq

structure DoubtCase where
  law : VersionId
  matter : String
  person : PhysicalPersonId
  time : Instant
  ordinary : SubjectId
  doubtOfLaw : VersionId → String → Prop
  invalidityReading : Option Canon14InvalidityReading
  doubtOfFact : VersionId → String → Prop
  ordinaryFor : SubjectId → PhysicalPersonId → Prop
  actualOrdinary : ordinaryFor ordinary person
  reservedTo : Option SubjectId
  actualReservation : SubjectId → VersionId → String → Prop
  reservationSummaryCoherent : ∀ authority,
    reservedTo = some authority ↔ actualReservation authority law matter
  reservationSurveyComplete : Prop
  competentReservedAuthority : SubjectId → VersionId → Prop
  usuallyGrants : SubjectId → VersionId → String → Prop

def DoesNotObligeByCanon14 (c : DoubtCase) : Prop :=
  c.doubtOfLaw c.law c.matter

/-- The wider reading of non urgent reaches an invalidating or
disqualifying effect; the narrower reading does not conclude this. -/
def InvalidatingEffectSuspendedByCanon14
    (c : DoubtCase) (classification : CanonLaw.Stage4.ExpressInvalidity.InvalidityClassification) : Prop :=
  c.doubtOfLaw c.law c.matter ∧ classification.law = c.law ∧
  CanonLaw.Stage4.ExpressInvalidity.ClassifiableByCanon10 classification ∧
  c.invalidityReading = some .invalidatingEffectSuspended

def MayDispenseInFactDoubtByCanon14 (c : DoubtCase) : Prop :=
  c.doubtOfFact c.law c.matter ∧ c.reservationSurveyComplete ∧
  (c.reservedTo = none ∨
    ∃ authority, c.reservedTo = some authority ∧
      c.competentReservedAuthority authority c.law ∧
      c.usuallyGrants authority c.law c.matter)

theorem law_doubt_prevents_obligation_even_for_express_invalidating_law
    (c : DoubtCase)
    (classification : CanonLaw.Stage4.ExpressInvalidity.InvalidityClassification)
    (_sameLaw : classification.law = c.law)
    (_invalidating :
      CanonLaw.Stage4.ExpressInvalidity.ClassifiableByCanon10 classification)
    (doubt : c.doubtOfLaw c.law c.matter) :
    DoesNotObligeByCanon14 c := doubt

theorem reserved_fact_doubt_needs_usual_grant
    (c : DoubtCase) (authority : SubjectId)
    (selected : c.reservedTo = some authority)
    (may : MayDispenseInFactDoubtByCanon14 c) :
    c.usuallyGrants authority c.law c.matter := by
  rcases may.2.2 with none | ⟨other, selectedOther, _, usual⟩
  · rw [selected] at none
    cases none
  · have same := Option.some.inj (selected.symm.trans selectedOther)
    rw [← same] at usual
    exact usual

inductive KnowledgeObject where
  | law | penalty | ownFact | notoriousOtherFact | nonnotoriousOtherFact
  deriving DecidableEq

structure IgnoranceCase where
  law : VersionId
  person : PhysicalPersonId
  object : KnowledgeObject
  atTime : Instant
  ignorant : VersionId → PhysicalPersonId → KnowledgeObject → Instant → Prop
  mistaken : VersionId → PhysicalPersonId → KnowledgeObject → Instant → Prop
  lawHasEffect : VersionId → PhysicalPersonId → Prop
  expressKnowledgeException : Option VersionId
  expresslyMakesKnowledgeRelevant : VersionId → VersionId → Prop
  exceptionSurveyComplete : Prop
  contraryKnowledgeProved : VersionId → PhysicalPersonId → KnowledgeObject → Prop

structure InvalidityIgnoranceCase where
  ignorance : IgnoranceCase
  classification : CanonLaw.Stage4.ExpressInvalidity.InvalidityClassification
  sameLaw : classification.law = ignorance.law
  invalidatingOrDisqualifying :
    CanonLaw.Stage4.ExpressInvalidity.ClassifiableByCanon10 classification

def ExpressExceptionByCanon15p1 (c : InvalidityIgnoranceCase) : Prop :=
  ∃ exception, c.ignorance.expresslyMakesKnowledgeRelevant exception c.ignorance.law

def EffectUnaffectedByIgnoranceByCanon15p1
    (c : InvalidityIgnoranceCase) : Prop :=
  c.ignorance.object = .law ∧
  c.ignorance.lawHasEffect c.ignorance.law c.ignorance.person ∧
  c.ignorance.exceptionSurveyComplete ∧
  ¬ ExpressExceptionByCanon15p1 c

/-- C.15 §2 presumes the alternative of ignorance or error; this is an
    evidentiary presumption, not proof of an actual mental state. -/
def PresumedIgnoranceOrErrorByCanon15p2 (c : IgnoranceCase) : Prop :=
  c.object = .nonnotoriousOtherFact ∧
  ¬ c.contraryKnowledgeProved c.law c.person c.object

/-- Compatibility name for the combined ignorance-or-error presumption. -/
abbrev PresumedIgnoranceByCanon15p2 := PresumedIgnoranceOrErrorByCanon15p2

theorem ignorance_does_not_defeat_effect_without_express_exception
    (c : InvalidityIgnoranceCase)
    (objectLaw : c.ignorance.object = .law)
    (_ignorant : c.ignorance.ignorant c.ignorance.law
      c.ignorance.person c.ignorance.object c.ignorance.atTime)
    (effect : c.ignorance.lawHasEffect c.ignorance.law c.ignorance.person)
    (survey : c.ignorance.exceptionSurveyComplete)
    (noException : ¬ ExpressExceptionByCanon15p1 c) :
    EffectUnaffectedByIgnoranceByCanon15p1 c :=
  ⟨objectLaw, effect, survey, noException⟩

theorem error_does_not_defeat_effect_without_express_exception
    (c : InvalidityIgnoranceCase)
    (objectLaw : c.ignorance.object = .law)
    (_mistaken : c.ignorance.mistaken c.ignorance.law
      c.ignorance.person c.ignorance.object c.ignorance.atTime)
    (effect : c.ignorance.lawHasEffect c.ignorance.law c.ignorance.person)
    (survey : c.ignorance.exceptionSurveyComplete)
    (noException : ¬ ExpressExceptionByCanon15p1 c) :
    EffectUnaffectedByIgnoranceByCanon15p1 c :=
  ⟨objectLaw, effect, survey, noException⟩

theorem express_knowledge_exception_blocks_canon15p1_default
    (c : InvalidityIgnoranceCase) (v : VersionId)
    (express : c.ignorance.expresslyMakesKnowledgeRelevant v c.ignorance.law) :
    ¬ EffectUnaffectedByIgnoranceByCanon15p1 c := by
  intro unaffected
  exact unaffected.2.2.2 ⟨v, express⟩

theorem ignorance_of_own_fact_is_not_presumed
    (c : IgnoranceCase) (own : c.object = .ownFact) :
    ¬ PresumedIgnoranceByCanon15p2 c := by
  intro presumed
  unfold PresumedIgnoranceByCanon15p2 PresumedIgnoranceOrErrorByCanon15p2 at presumed
  rw [own] at presumed
  cases presumed.1

theorem proven_knowledge_rebuts_other_fact_presumption
    (c : IgnoranceCase)
    (proved : c.contraryKnowledgeProved c.law c.person c.object) :
    ¬ PresumedIgnoranceByCanon15p2 c :=
  fun presumed => presumed.2 proved

end CanonLaw.Stage4.DoubtAndIgnorance
