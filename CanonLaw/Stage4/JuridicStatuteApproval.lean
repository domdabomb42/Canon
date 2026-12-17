import CanonLaw.Stage4.JuridicPersonPublicity
import CanonLaw.Stage4.Statutes

/-! C.117, local witness in
`data/processed/reconciled-candidate-inventory.json`. Approval of the
identified statutes by competent authority is a necessary condition for
acquiring personality, independent of c.116's grant route. -/
namespace CanonLaw.Stage4.JuridicStatuteApproval

open CanonLaw.Ontology

structure AcquisitionCase where
  grant : JuridicPersonPublicity.PersonalityGrantCase
  statutes : Statutes.ProperStatutesCase
  sameEntity : grant.mission.entity.identity = statutes.entity.identity
  intendsPersonality : JuridicPersonId → Prop
  approvedBy : ActId → ActId → SubjectId → Prop
  competentApprover : SubjectId → JuridicPersonId → Prop

def CompetentlyApprovedStatutes (c : AcquisitionCase) : Prop :=
  ∃ approval authority,
    c.approvedBy approval c.statutes.ordinance authority ∧
    c.competentApprover authority c.statutes.entity.identity

inductive MayAcquirePersonalityUnderCanons116And117
    (c : AcquisitionCase) : Prop where
  | approvedGrant :
      c.intendsPersonality c.statutes.entity.identity →
      JuridicPersonPublicity.GrantedPersonalityByCanon116p2
        c.grant c.grant.mission.entity.publicity →
      CompetentlyApprovedStatutes c →
      MayAcquirePersonalityUnderCanons116And117 c

theorem unapproved_statutes_block_personality_acquisition
    (c : AcquisitionCase)
    (noApproval : ¬ CompetentlyApprovedStatutes c) :
    ¬ MayAcquirePersonalityUnderCanons116And117 c := by
  intro acquired
  cases acquired with
  | approvedGrant _ _ approval => exact noApproval approval

theorem incompetent_approval_alone_does_not_satisfy_canon117
    (c : AcquisitionCase)
    (noCompetentApprover : ∀ authority,
      ¬ c.competentApprover authority c.statutes.entity.identity) :
    ¬ CompetentlyApprovedStatutes c := by
  intro approved
  rcases approved with ⟨_, authority, _, competent⟩
  exact noCompetentApprover authority competent

theorem personality_grant_with_approved_statutes_passes_both_gates
    (c : AcquisitionCase)
    (intends : c.intendsPersonality c.statutes.entity.identity)
    (grant : JuridicPersonPublicity.GrantedPersonalityByCanon116p2
      c.grant c.grant.mission.entity.publicity)
    (approved : CompetentlyApprovedStatutes c) :
    MayAcquirePersonalityUnderCanons116And117 c :=
  .approvedGrant intends grant approved

end CanonLaw.Stage4.JuridicStatuteApproval
