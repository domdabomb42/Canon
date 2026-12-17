import CanonLaw.Stage4.GovernancePowerKinds

/-! C.136, local witness in
`data/processed/reconciled-candidate-inventory.json`. Subject status and a
traveler's actual presence are distinct factual routes; the c.13 §2 n.2
binding premise remains explicit. -/
namespace CanonLaw.Stage4.ExecutiveTerritorialScope

open CanonLaw.Ontology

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
  actor : facts.facts.participant act authority .actor
  executivePowerOver : SubjectId → TerritoryId → Instant → Prop
  actualPower : executivePowerOver authority territory instant
  subjectOf : SubjectId → SubjectId → Instant → Prop
  actuallyPresentIn : SubjectId → TerritoryId → Instant → Prop
  authorityPresentIn : SubjectId → TerritoryId → Instant → Prop
  travelerAt : SubjectId → Instant → Prop
  purpose : ExecutivePurpose
  law : Option VersionId
  universal : VersionId → Prop
  particular : VersionId → TerritoryId → Prop
  boundByCanon13p2n2 : SubjectId → VersionId → Instant → Prop
  matterNatureExcepts : Prop
  lawExcepts : Prop

def SubjectRouteByCanon136 (c : ExecutiveTerritoryCase) : Prop :=
  c.subjectOf c.person c.authority c.instant

def TravelerRouteByCanon136 (c : ExecutiveTerritoryCase) : Prop :=
  c.travelerAt c.person c.instant ∧
  c.actuallyPresentIn c.person c.territory c.instant ∧
  (c.purpose = .grantFavor ∨
    ∃ law, c.law = some law ∧
      ((c.purpose = .executeUniversalLaw ∧ c.universal law) ∨
        (c.purpose = .executeParticularLaw ∧
          c.particular law c.territory)) ∧
      c.boundByCanon13p2n2 c.person law c.instant)

def MayExerciseExecutivePowerByCanon136
    (c : ExecutiveTerritoryCase) : Prop :=
  ¬ c.matterNatureExcepts ∧ ¬ c.lawExcepts ∧
  (SubjectRouteByCanon136 c ∨ TravelerRouteByCanon136 c)

theorem subject_route_does_not_require_presence_in_territory
    (c : ExecutiveTerritoryCase)
    (subject : c.subjectOf c.person c.authority c.instant)
    (_absent : ¬ c.actuallyPresentIn c.person c.territory c.instant)
    (_authorityAbsent : ¬ c.authorityPresentIn c.authority
      c.territory c.instant)
    (nature : ¬ c.matterNatureExcepts)
    (law : ¬ c.lawExcepts) :
    MayExerciseExecutivePowerByCanon136 c :=
  ⟨nature, law, Or.inl subject⟩

theorem traveler_favor_route_needs_actual_presence
    (c : ExecutiveTerritoryCase)
    (traveler : c.travelerAt c.person c.instant)
    (present : c.actuallyPresentIn c.person c.territory c.instant)
    (favor : c.purpose = .grantFavor)
    (nature : ¬ c.matterNatureExcepts)
    (law : ¬ c.lawExcepts) :
    MayExerciseExecutivePowerByCanon136 c :=
  ⟨nature, law, Or.inr ⟨traveler, present, Or.inl favor⟩⟩

theorem nonpresent_nonsubject_has_no_canon136_route
    (c : ExecutiveTerritoryCase)
    (notSubject : ¬ c.subjectOf c.person c.authority c.instant)
    (notPresent : ¬ c.actuallyPresentIn c.person c.territory c.instant) :
    ¬ MayExerciseExecutivePowerByCanon136 c := by
  intro permitted
  rcases permitted.2.2 with subject | ⟨_, present, _⟩
  · exact notSubject subject
  · exact notPresent present

theorem nature_exception_blocks_both_territorial_routes
    (c : ExecutiveTerritoryCase)
    (exception : c.matterNatureExcepts) :
    ¬ MayExerciseExecutivePowerByCanon136 c := by
  intro permitted
  exact permitted.1 exception

end CanonLaw.Stage4.ExecutiveTerritorialScope
