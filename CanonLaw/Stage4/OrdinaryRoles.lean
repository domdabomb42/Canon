import CanonLaw.Stage4.GovernancePowerRules

/-! C.134 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. Institutional roles
are supplied by a contextual model; holding an unrelated office does not
silently confer an ordinary's title or a bishop-named executive faculty. -/
namespace CanonLaw.Stage4.OrdinaryRoles

open CanonLaw.Ontology

structure OrdinaryRoleContext where
  facts : FactualModel
  atTime : Instant
  church : TerritoryId
  faithful : SubjectId
  romanPontiff : SubjectId → Instant → Prop
  diocesanBishopOf : SubjectId → TerritoryId → Instant → Prop
  headsParticularChurchOrCommunity : SubjectId → TerritoryId → Instant → Prop
  particularOrEquivalentByCanon368 : TerritoryId → Instant → Prop
  generalOrdinaryExecutivePowerIn : SubjectId → TerritoryId → Instant → Prop
  vicarGeneralOf : SubjectId → TerritoryId → Instant → Prop
  episcopalVicarOf : SubjectId → TerritoryId → Instant → Prop
  majorSuperiorOf : SubjectId → InstitutionId → Instant → Prop
  clericalReligiousInstituteOfPontificalRight : InstitutionId → Prop
  clericalSocietyOfApostolicLifeOfPontificalRight : InstitutionId → Prop
  memberOfInstitute : SubjectId → InstitutionId → Instant → Prop
  majorSuperiorHasOrdinaryExecutivePower :
    SubjectId → InstitutionId → Instant → Prop
  equivalentByCanon381p2 : SubjectId → TerritoryId → Instant → Prop
  bishopNamedExecutiveByCanon : VersionId → ActId → TerritoryId → Prop
  applicableCanonAt : VersionId → Instant → Prop
  competentToGrantSpecialMandate : SubjectId → ActId → TerritoryId → Instant → Prop
  specialMandateGrantedBy : WitnessId → SubjectId → SubjectId → ActId → TerritoryId → Instant → Prop
  specialMandateOperative : WitnessId → Instant → Prop

inductive OrdinaryByCanon134p1
    (c : OrdinaryRoleContext) (person : SubjectId) : Prop where
  | pontiff : c.romanPontiff person c.atTime →
      OrdinaryByCanon134p1 c person
  | diocesanBishop : c.diocesanBishopOf person c.church c.atTime →
      OrdinaryByCanon134p1 c person
  | equivalentLeader :
      c.headsParticularChurchOrCommunity person c.church c.atTime →
      c.particularOrEquivalentByCanon368 c.church c.atTime →
      OrdinaryByCanon134p1 c person
  | vicarGeneral : c.vicarGeneralOf person c.church c.atTime →
      c.generalOrdinaryExecutivePowerIn person c.church c.atTime →
      OrdinaryByCanon134p1 c person
  | episcopalVicar : c.episcopalVicarOf person c.church c.atTime →
      c.generalOrdinaryExecutivePowerIn person c.church c.atTime →
      OrdinaryByCanon134p1 c person
  | religiousSuperior (institute : InstitutionId) :
      c.majorSuperiorOf person institute c.atTime →
      c.clericalReligiousInstituteOfPontificalRight institute →
      c.memberOfInstitute c.faithful institute c.atTime →
      c.majorSuperiorHasOrdinaryExecutivePower person institute c.atTime →
      OrdinaryByCanon134p1 c person
  | societySuperior (society : InstitutionId) :
      c.majorSuperiorOf person society c.atTime →
      c.clericalSocietyOfApostolicLifeOfPontificalRight society →
      c.memberOfInstitute c.faithful society c.atTime →
      c.majorSuperiorHasOrdinaryExecutivePower person society c.atTime →
      OrdinaryByCanon134p1 c person

inductive LocalOrdinaryByCanon134p2
    (c : OrdinaryRoleContext) (person : SubjectId) : Prop where
  | pontiff : c.romanPontiff person c.atTime →
      LocalOrdinaryByCanon134p2 c person
  | diocesanBishop : c.diocesanBishopOf person c.church c.atTime →
      LocalOrdinaryByCanon134p2 c person
  | equivalentLeader :
      c.headsParticularChurchOrCommunity person c.church c.atTime →
      c.particularOrEquivalentByCanon368 c.church c.atTime →
      LocalOrdinaryByCanon134p2 c person
  | vicarGeneral : c.vicarGeneralOf person c.church c.atTime →
      c.generalOrdinaryExecutivePowerIn person c.church c.atTime →
      LocalOrdinaryByCanon134p2 c person
  | episcopalVicar : c.episcopalVicarOf person c.church c.atTime →
      c.generalOrdinaryExecutivePowerIn person c.church c.atTime →
      LocalOrdinaryByCanon134p2 c person

theorem every_local_ordinary_has_canon134_ordinary_route
    (c : OrdinaryRoleContext) (person : SubjectId)
    (locallyOrdinary : LocalOrdinaryByCanon134p2 c person) :
    OrdinaryByCanon134p1 c person := by
  cases locallyOrdinary with
  | pontiff h => exact .pontiff h
  | diocesanBishop h => exact .diocesanBishop h
  | equivalentLeader h scope => exact .equivalentLeader h scope
  | vicarGeneral role power => exact .vicarGeneral role power
  | episcopalVicar role power => exact .episcopalVicar role power

theorem major_superior_route_requires_membership
    (c : OrdinaryRoleContext) (person : SubjectId)
    (noMembership : ∀ institution,
      ¬ c.memberOfInstitute c.faithful institution c.atTime) :
    ¬ (∃ institute,
      c.majorSuperiorOf person institute c.atTime ∧
      c.clericalReligiousInstituteOfPontificalRight institute ∧
      c.memberOfInstitute c.faithful institute c.atTime ∧
      c.majorSuperiorHasOrdinaryExecutivePower person institute c.atTime) := by
  intro h
  rcases h with ⟨institute, _, _, member, _⟩
  exact noMembership institute member

theorem identified_major_superior_of_pontifical_religious_institute_is_ordinary
    (c : OrdinaryRoleContext) (person : SubjectId) (institute : InstitutionId)
    (superior : c.majorSuperiorOf person institute c.atTime)
    (pontifical : c.clericalReligiousInstituteOfPontificalRight institute)
    (member : c.memberOfInstitute c.faithful institute c.atTime)
    (executivePower : c.majorSuperiorHasOrdinaryExecutivePower person institute c.atTime) :
    OrdinaryByCanon134p1 c person :=
  .religiousSuperior institute superior pontifical member executivePower

def BishopNamedExecutiveMatterByCanon134p3
    (c : OrdinaryRoleContext) (act : ActId) : Prop :=
  ∃ provision, c.applicableCanonAt provision c.atTime ∧
    c.bishopNamedExecutiveByCanon provision act c.church

def SpecialMandateForBishopNamedActByCanon134p3
    (c : OrdinaryRoleContext) (person : SubjectId) (act : ActId) : Prop :=
  ∃ witness grantor,
    c.competentToGrantSpecialMandate grantor act c.church c.atTime ∧
    c.specialMandateGrantedBy witness grantor person act c.church c.atTime ∧
    c.specialMandateOperative witness c.atTime

def BishopNamedExecutivePowerByCanon134p3
    (c : OrdinaryRoleContext) (person : SubjectId)
    (act : ActId) : Prop :=
  BishopNamedExecutiveMatterByCanon134p3 c act ∧
  (c.diocesanBishopOf person c.church c.atTime ∨
   c.equivalentByCanon381p2 person c.church c.atTime ∨
   ((c.vicarGeneralOf person c.church c.atTime ∨
      c.episcopalVicarOf person c.church c.atTime) ∧
    c.generalOrdinaryExecutivePowerIn person c.church c.atTime ∧
    SpecialMandateForBishopNamedActByCanon134p3 c person act))

theorem vicar_without_special_mandate_has_no_canon134p3_route
    (c : OrdinaryRoleContext) (person : SubjectId) (act : ActId)
    (notBishop : ¬ c.diocesanBishopOf person c.church c.atTime)
    (notEquivalent : ¬ c.equivalentByCanon381p2 person c.church c.atTime)
    (noMandate : ¬ SpecialMandateForBishopNamedActByCanon134p3 c person act) :
    ¬ BishopNamedExecutivePowerByCanon134p3 c person act := by
  intro route
  rcases route.2 with bishop | equivalent | ⟨_, _, mandate⟩
  · exact notBishop bishop
  · exact notEquivalent equivalent
  · exact noMandate mandate

theorem bishop_named_mandate_is_specific_to_act
    (c : OrdinaryRoleContext) (person : SubjectId)
    (first second : ActId)
    (notBishop : ¬ c.diocesanBishopOf person c.church c.atTime)
    (notEquivalent : ¬ c.equivalentByCanon381p2 person c.church c.atTime)
    (_firstMandate : SpecialMandateForBishopNamedActByCanon134p3 c person first)
    (noSecondMandate : ¬ SpecialMandateForBishopNamedActByCanon134p3 c person second) :
    ¬ BishopNamedExecutivePowerByCanon134p3 c person second :=
  vicar_without_special_mandate_has_no_canon134p3_route c person second
    notBishop notEquivalent noSecondMandate

end CanonLaw.Stage4.OrdinaryRoles
