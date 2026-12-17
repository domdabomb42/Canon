import CanonLaw.Stage4.JuridicStatuteApproval

/-! C.114 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. Purpose, ecclesial
mission, transcendence of individual aims, and the efficiency of foreseen
means are separate contextual assessments. -/
namespace CanonLaw.Stage4.JuridicPersonPurpose

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons

inductive WorkKind where | piety | apostolate | charity
  deriving DecidableEq
inductive WorkMode where | spiritual | temporal
  deriving DecidableEq

structure JuridicPurposeCase where
  entity : Entity
  purpose : String
  pursues : JuridicPersonId → String → Prop
  identifiedPurpose : pursues entity.identity purpose
  compatibleWithChurchMission : String → Prop
  transcendsIndividualPurposes : JuridicPersonId → String → Prop
  workKind : String → WorkKind → Prop
  workMode : String → WorkMode → Prop
  trulyUseful : String → Prop
  foreseenMeans : JuridicPersonId → String → Prop
  meansEfficientFor : JuridicPersonId → String → String → Prop
  allCircumstancesConsidered : JuridicPersonId → Prop

def Canon114PurposeQualified (c : JuridicPurposeCase) : Prop :=
  c.compatibleWithChurchMission c.purpose ∧
    c.transcendsIndividualPurposes c.entity.identity c.purpose

inductive Canon114PurposeKind (c : JuridicPurposeCase) : Prop where
  | piety (mode : WorkMode) :
      c.workKind c.purpose .piety → c.workMode c.purpose mode →
      Canon114PurposeKind c
  | apostolate (mode : WorkMode) :
      c.workKind c.purpose .apostolate → c.workMode c.purpose mode →
      Canon114PurposeKind c
  | charity (mode : WorkMode) :
      c.workKind c.purpose .charity → c.workMode c.purpose mode →
      Canon114PurposeKind c

structure FormationCase where
  purpose : JuridicPurposeCase
  grant : JuridicPersonPublicity.PersonalityGrantCase
  sameEntity : purpose.entity.identity = grant.mission.entity.identity
  grantRoute : JuridicPersonPublicity.GrantedPersonalityByCanon116p2
    grant grant.mission.entity.publicity

def HasForeseenEfficientMeans (c : JuridicPurposeCase) : Prop :=
  ∃ means, c.foreseenMeans c.entity.identity means ∧
    c.meansEfficientFor c.entity.identity means c.purpose

/-- P.3 is a limit on competent conferral, not a claim that these facts
alone grant personality. The c.116 route remains explicit in the case. -/
inductive ConferableByCanon114p3 (c : FormationCase) : Prop where
  | suitable :
      Canon114PurposeQualified c.purpose →
      Canon114PurposeKind c.purpose →
      c.purpose.trulyUseful c.purpose.purpose →
      c.purpose.allCircumstancesConsidered c.purpose.entity.identity →
      HasForeseenEfficientMeans c.purpose →
      ConferableByCanon114p3 c

theorem charitable_spiritual_or_temporal_purpose_is_named_canon114_kind
    (c : JuridicPurposeCase) (mode : WorkMode)
    (charity : c.workKind c.purpose .charity)
    (modeFact : c.workMode c.purpose mode) :
    Canon114PurposeKind c :=
  .charity mode charity modeFact

theorem mission_compatible_but_merely_individual_purpose_is_insufficient
    (c : JuridicPurposeCase)
    (notTranscending : ¬ c.transcendsIndividualPurposes
      c.entity.identity c.purpose) :
    ¬ Canon114PurposeQualified c := by
  intro qualified
  exact notTranscending qualified.2

theorem no_foreseen_efficient_means_blocks_canon114_conferral
    (c : FormationCase)
    (noMeans : ¬ HasForeseenEfficientMeans c.purpose) :
    ¬ ConferableByCanon114p3 c := by
  intro conferrable
  cases conferrable with
  | suitable _ _ _ _ means => exact noMeans means

theorem useful_purpose_and_efficient_means_pass_canon114_limit
    (c : FormationCase)
    (qualified : Canon114PurposeQualified c.purpose)
    (named : Canon114PurposeKind c.purpose)
    (useful : c.purpose.trulyUseful c.purpose.purpose)
    (considered : c.purpose.allCircumstancesConsidered c.purpose.entity.identity)
    (means : HasForeseenEfficientMeans c.purpose) :
    ConferableByCanon114p3 c :=
  .suitable qualified named useful considered means

end CanonLaw.Stage4.JuridicPersonPurpose
