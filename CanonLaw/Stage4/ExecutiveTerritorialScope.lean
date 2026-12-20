import CanonLaw.Stage4.GovernancePowerKinds
import CanonLaw.Stage4.TerritorialLawScope

/-! C.136, local witness in
`data/processed/reconciled-candidate-inventory.json`. Subject status and a
traveler's actual presence are distinct factual routes; the c.13 §2 n.2
binding premise remains explicit. -/
namespace CanonLaw.Stage4.ExecutiveTerritorialScope

open CanonLaw.Ontology
open CanonLaw.Stage4.TerritorialLawScope

inductive ExecutivePurpose where
  | grantFavor | executeUniversalLaw | executeParticularLaw
  deriving DecidableEq

structure ExecutiveTerritoryCase where
  facts : CoherentFacts
  authority : SubjectId
  person : SubjectId
  act : ActId
  instant : Instant
  territory : TerritoryId
  executivePowerOver : SubjectId → TerritoryId → Instant → Prop
  actualPower : executivePowerOver authority territory instant
  subjectOf : SubjectId → SubjectId → Instant → Prop
  actuallyPresentIn : SubjectId → TerritoryId → Instant → Prop
  authorityPresentIn : SubjectId → TerritoryId → Instant → Prop
  travelerAt : SubjectId → Instant → Prop
  purpose : ExecutivePurpose
  law : Option VersionId
  executesLaw : ActId → VersionId → Prop
  bindingCase : TerritorialLawCase → Prop
  matterNatureException : ActId → SubjectId → SubjectId → TerritoryId → Instant → Prop
  applicableRestrictingLaw : VersionId → ActId → SubjectId → SubjectId → TerritoryId → Instant → Prop
  lawRestrictsExercise : VersionId → ActId → SubjectId → SubjectId → TerritoryId → Prop
  exceptionSurveyComplete : Prop

def ExecutiveTerritoryCase.matterNatureExcepts (c : ExecutiveTerritoryCase) : Prop :=
  c.matterNatureException c.act c.authority c.person c.territory c.instant

def ExecutiveTerritoryCase.lawExcepts (c : ExecutiveTerritoryCase) : Prop :=
  ∃ law, c.applicableRestrictingLaw law c.act c.authority c.person c.territory c.instant ∧
    c.lawRestrictsExercise law c.act c.authority c.person c.territory

def SameTerritorialBindingCaseByCanon136 (c : ExecutiveTerritoryCase) (b : TerritorialLawCase) : Prop :=
  c.bindingCase b ∧ c.person = .physical b.person ∧
    c.territory = b.place ∧ c.instant = b.time ∧ c.executesLaw c.act b.law

def SubjectRouteByCanon136 (c : ExecutiveTerritoryCase) : Prop :=
  c.subjectOf c.person c.authority c.instant

def TravelerRouteByCanon136 (c : ExecutiveTerritoryCase) : Prop :=
  c.travelerAt c.person c.instant ∧
  c.actuallyPresentIn c.person c.territory c.instant ∧
  (c.purpose = .grantFavor ∨
    (∃ b, SameTerritorialBindingCaseByCanon136 c b ∧
      ((c.purpose = .executeUniversalLaw ∧ BoundByCanon12p1 b) ∨
        (c.purpose = .executeParticularLaw ∧ BoundTravelerByCanon13n2 b))))

def MayExerciseExecutivePowerByCanon136
    (c : ExecutiveTerritoryCase) : Prop :=
  c.exceptionSurveyComplete ∧ ¬ c.matterNatureExcepts ∧ ¬ c.lawExcepts ∧
  (SubjectRouteByCanon136 c ∨ TravelerRouteByCanon136 c)

theorem subject_route_does_not_require_presence_in_territory
    (c : ExecutiveTerritoryCase)
    (subject : c.subjectOf c.person c.authority c.instant)
    (_absent : ¬ c.actuallyPresentIn c.person c.territory c.instant)
    (_authorityAbsent : ¬ c.authorityPresentIn c.authority
      c.territory c.instant)
    (survey : c.exceptionSurveyComplete)
    (nature : ¬ c.matterNatureExcepts)
    (law : ¬ c.lawExcepts) :
    MayExerciseExecutivePowerByCanon136 c :=
  ⟨survey,nature, law, Or.inl subject⟩

theorem traveler_favor_route_needs_actual_presence
    (c : ExecutiveTerritoryCase)
    (traveler : c.travelerAt c.person c.instant)
    (present : c.actuallyPresentIn c.person c.territory c.instant)
    (favor : c.purpose = .grantFavor)
    (survey : c.exceptionSurveyComplete)
    (nature : ¬ c.matterNatureExcepts)
    (law : ¬ c.lawExcepts) :
    MayExerciseExecutivePowerByCanon136 c :=
  ⟨survey,nature, law, Or.inr ⟨traveler, present, Or.inl favor⟩⟩

theorem nonpresent_nonsubject_has_no_canon136_route
    (c : ExecutiveTerritoryCase)
    (notSubject : ¬ c.subjectOf c.person c.authority c.instant)
    (notPresent : ¬ c.actuallyPresentIn c.person c.territory c.instant) :
    ¬ MayExerciseExecutivePowerByCanon136 c := by
  intro permitted
  rcases permitted.2.2.2 with subject | ⟨_, present, _⟩
  · exact notSubject subject
  · exact notPresent present

theorem nature_exception_blocks_both_territorial_routes
    (c : ExecutiveTerritoryCase)
    (exception : c.matterNatureExcepts) :
    ¬ MayExerciseExecutivePowerByCanon136 c := by
  intro permitted
  exact permitted.2.1 exception

end CanonLaw.Stage4.ExecutiveTerritorialScope
