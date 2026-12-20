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
  hasJuridicPersonality : JuridicPersonId → Prop
  purpose : String
  properFunction : String
  definedPurposes : JuridicPersonId → String → Prop
  entrustedProperFunction : JuridicPersonId → String → Prop
  functionWithinPurpose : JuridicPersonId → String → String → Prop
  authorizedInNameOfChurch : JuridicPersonId → String → Prop
  accordingToLaw : JuridicPersonId → String → Prop
  forPublicGood : JuridicPersonId → String → Prop
  publicQualificationReviewComplete : Prop

def QualifiesAsPublicByCanon116p1 (c : PublicMissionCase) : Prop :=
  c.constitutedByCompetentEcclesiasticalAuthority c.entity.identity ∧
  c.definedPurposes c.entity.identity c.purpose ∧
  c.entrustedProperFunction c.entity.identity c.properFunction ∧
  c.functionWithinPurpose c.entity.identity c.properFunction c.purpose ∧
  c.authorizedInNameOfChurch c.entity.identity c.properFunction ∧
  c.accordingToLaw c.entity.identity c.properFunction ∧
  c.forPublicGood c.entity.identity c.properFunction

inductive MissionCategoryByCanon116p1 (c : PublicMissionCase) : Publicity → Prop where
  | publicEntity :
      QualifiesAsPublicByCanon116p1 c →
      MissionCategoryByCanon116p1 c .publicEntity
  | privateEntity :
      c.publicQualificationReviewComplete →
      ¬ QualifiesAsPublicByCanon116p1 c →
      MissionCategoryByCanon116p1 c .privateEntity

def ClassifiedByCanon116p1 (c : PublicMissionCase) (status : Publicity) : Prop :=
  c.hasJuridicPersonality c.entity.identity ∧ MissionCategoryByCanon116p1 c status

theorem public_juridic_person_requires_public_mission
    (c : PublicMissionCase)
    (classified : ClassifiedByCanon116p1 c .publicEntity) :
    c.authorizedInNameOfChurch c.entity.identity c.properFunction ∧
      c.forPublicGood c.entity.identity c.properFunction := by
  cases classified.2 with
  | publicEntity qualification => exact ⟨qualification.2.2.2.2.1, qualification.2.2.2.2.2.2⟩

theorem complete_review_without_public_mission_classifies_private
    (c : PublicMissionCase)
    (personality : c.hasJuridicPersonality c.entity.identity)
    (review : c.publicQualificationReviewComplete)
    (notPublic : ¬ QualifiesAsPublicByCanon116p1 c) :
    ClassifiedByCanon116p1 c .privateEntity :=
  ⟨personality, .privateEntity review notPublic⟩

structure PersonalityGrantCase where
  mission : PublicMissionCase
  missionStatusCoherent : ∀ status,
    MissionCategoryByCanon116p1 mission status → mission.entity.publicity = status
  lawGrant : VersionId → JuridicPersonId → Prop
  lawApplicable : VersionId → JuridicPersonId → Prop
  specialDecree : ActId → JuridicPersonId → Prop
  expresslyGrants : ActId → JuridicPersonId → Prop
  issuerOf : ActId → SubjectId → Prop
  competentAuthorityFor : SubjectId → JuridicPersonId → Prop

def CompetentIssuerForEntity (c : PersonalityGrantCase) (decree : ActId) : Prop :=
  ∃ authority, c.issuerOf decree authority ∧
    c.competentAuthorityFor authority c.mission.entity.identity

inductive GrantedPersonalityByCanon116p2
    (c : PersonalityGrantCase) : Publicity → Prop where
  | publicByLaw (law : VersionId) :
      MissionCategoryByCanon116p1 c.mission .publicEntity →
      c.lawGrant law c.mission.entity.identity →
      c.lawApplicable law c.mission.entity.identity →
      GrantedPersonalityByCanon116p2 c .publicEntity
  | publicByDecree (decree : ActId) :
      MissionCategoryByCanon116p1 c.mission .publicEntity →
      c.specialDecree decree c.mission.entity.identity →
      c.expresslyGrants decree c.mission.entity.identity →
      CompetentIssuerForEntity c decree →
      GrantedPersonalityByCanon116p2 c .publicEntity
  | privateByDecree (decree : ActId) :
      MissionCategoryByCanon116p1 c.mission .privateEntity →
      c.specialDecree decree c.mission.entity.identity →
      c.expresslyGrants decree c.mission.entity.identity →
      CompetentIssuerForEntity c decree →
      GrantedPersonalityByCanon116p2 c .privateEntity

theorem private_personality_requires_express_special_decree
    (c : PersonalityGrantCase)
    (granted : GrantedPersonalityByCanon116p2 c .privateEntity) :
    ∃ decree, c.specialDecree decree c.mission.entity.identity ∧
      c.expresslyGrants decree c.mission.entity.identity ∧
      CompetentIssuerForEntity c decree := by
  cases granted with
  | privateByDecree decree _ special express competent =>
      exact ⟨decree, special, express, competent⟩

theorem public_personality_can_be_granted_by_law
    (c : PersonalityGrantCase) (law : VersionId)
    (publicStatus : MissionCategoryByCanon116p1 c.mission .publicEntity)
    (grant : c.lawGrant law c.mission.entity.identity)
    (applicable : c.lawApplicable law c.mission.entity.identity) :
    GrantedPersonalityByCanon116p2 c .publicEntity :=
  .publicByLaw law publicStatus grant applicable

end CanonLaw.Stage4.JuridicPersonPublicity
