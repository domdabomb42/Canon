import CanonLaw.Stage4.JuridicPersons
import CanonLaw.Sources.Identity

/-! C.116 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Public mission and
the route by which juridic personality is granted are separate. Private
classification requires an established negative assessment of public
qualification, not mere missing evidence. -/
namespace CanonLaw.Stage4.JuridicPersonPublicity

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons

structure PublicMissionCase where
  entity : Entity
  constitutedByCompetentEcclesiasticalAuthority : JuridicPersonId → Prop
  definedPurposes : JuridicPersonId → Prop
  entrustedProperFunction : JuridicPersonId → Prop
  actsInNameOfChurch : JuridicPersonId → Prop
  accordingToLaw : JuridicPersonId → Prop
  forPublicGood : JuridicPersonId → Prop
  publicQualificationReviewComplete : Prop

def QualifiesAsPublicByCanon116p1 (c : PublicMissionCase) : Prop :=
  c.constitutedByCompetentEcclesiasticalAuthority c.entity.identity ∧
  c.definedPurposes c.entity.identity ∧
  c.entrustedProperFunction c.entity.identity ∧
  c.actsInNameOfChurch c.entity.identity ∧
  c.accordingToLaw c.entity.identity ∧
  c.forPublicGood c.entity.identity

inductive ClassifiedByCanon116p1 (c : PublicMissionCase) : Publicity → Prop where
  | publicEntity :
      QualifiesAsPublicByCanon116p1 c →
      ClassifiedByCanon116p1 c .publicEntity
  | privateEntity :
      c.publicQualificationReviewComplete →
      ¬ QualifiesAsPublicByCanon116p1 c →
      ClassifiedByCanon116p1 c .privateEntity

theorem public_juridic_person_requires_public_mission
    (c : PublicMissionCase)
    (classified : ClassifiedByCanon116p1 c .publicEntity) :
    c.actsInNameOfChurch c.entity.identity ∧
      c.forPublicGood c.entity.identity := by
  cases classified with
  | publicEntity qualification => exact ⟨qualification.2.2.2.1, qualification.2.2.2.2.2⟩

theorem complete_review_without_public_mission_classifies_private
    (c : PublicMissionCase)
    (review : c.publicQualificationReviewComplete)
    (notPublic : ¬ QualifiesAsPublicByCanon116p1 c) :
    ClassifiedByCanon116p1 c .privateEntity :=
  .privateEntity review notPublic

structure PersonalityGrantCase where
  mission : PublicMissionCase
  missionStatusCoherent : ∀ status,
    ClassifiedByCanon116p1 mission status → mission.entity.publicity = status
  lawGrant : VersionId → JuridicPersonId → Prop
  specialDecree : ActId → JuridicPersonId → Prop
  expresslyGrants : ActId → JuridicPersonId → Prop
  competentIssuer : ActId → Prop

inductive GrantedPersonalityByCanon116p2
    (c : PersonalityGrantCase) : Publicity → Prop where
  | publicByLaw (law : VersionId) :
      ClassifiedByCanon116p1 c.mission .publicEntity →
      c.lawGrant law c.mission.entity.identity →
      GrantedPersonalityByCanon116p2 c .publicEntity
  | publicByDecree (decree : ActId) :
      ClassifiedByCanon116p1 c.mission .publicEntity →
      c.specialDecree decree c.mission.entity.identity →
      c.expresslyGrants decree c.mission.entity.identity →
      c.competentIssuer decree →
      GrantedPersonalityByCanon116p2 c .publicEntity
  | privateByDecree (decree : ActId) :
      ClassifiedByCanon116p1 c.mission .privateEntity →
      c.specialDecree decree c.mission.entity.identity →
      c.expresslyGrants decree c.mission.entity.identity →
      c.competentIssuer decree →
      GrantedPersonalityByCanon116p2 c .privateEntity

theorem private_personality_requires_express_special_decree
    (c : PersonalityGrantCase)
    (granted : GrantedPersonalityByCanon116p2 c .privateEntity) :
    ∃ decree, c.specialDecree decree c.mission.entity.identity ∧
      c.expresslyGrants decree c.mission.entity.identity ∧
      c.competentIssuer decree := by
  cases granted with
  | privateByDecree decree _ special express competent =>
      exact ⟨decree, special, express, competent⟩

theorem public_personality_can_be_granted_by_law
    (c : PersonalityGrantCase) (law : VersionId)
    (publicStatus : ClassifiedByCanon116p1 c.mission .publicEntity)
    (grant : c.lawGrant law c.mission.entity.identity) :
    GrantedPersonalityByCanon116p2 c .publicEntity :=
  .publicByLaw law publicStatus grant

end CanonLaw.Stage4.JuridicPersonPublicity
