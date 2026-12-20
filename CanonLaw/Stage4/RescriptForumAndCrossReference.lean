import CanonLaw.Stage4.AdministrativeActs

/-! Cc.74–75, local witness in
`data/processed/reconciled-candidate-inventory.json`. The first concerns an
established oral favor and separate forum-specific consequences; the second
routes an identified rescript to the applicable privilege/dispensation norms. -/
namespace CanonLaw.Stage4.RescriptForumAndCrossReference

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

structure OralFavorCase where
  favor : ActId
  beneficiary : SubjectId
  grantor : SubjectId
  grantedOrally : ActId → SubjectId → SubjectId → Prop
  establishedGrant : grantedOrally favor grantor beneficiary
  proofRequestedBy : ActId → SubjectId → SubjectId → ActId → Governance.Forum → Prop
  legitimateRequest : ActId → Prop

def MayUseInInternalForumByCanon74 (c : OralFavorCase) : Prop :=
  c.grantedOrally c.favor c.grantor c.beneficiary

def ExternalProofDutyByCanon74 (c : OralFavorCase) : Prop :=
  ∃ request requester,
    c.proofRequestedBy request requester c.beneficiary c.favor .external ∧
    c.legitimateRequest request

theorem oral_grant_can_be_used_in_internal_forum (c : OralFavorCase) :
    MayUseInInternalForumByCanon74 c := c.establishedGrant

theorem legitimate_request_triggers_external_proof_duty
    (c : OralFavorCase) (request : ActId) (requester : SubjectId)
    (requested : c.proofRequestedBy request requester c.beneficiary c.favor .external)
    (legitimate : c.legitimateRequest request) :
    ExternalProofDutyByCanon74 c :=
  ⟨request, requester, requested, legitimate⟩

theorem illegitimate_requests_alone_do_not_trigger_canon74_duty
    (c : OralFavorCase)
    (noneLegitimate : ∀ request requester,
      c.proofRequestedBy request requester c.beneficiary c.favor .external →
      ¬ c.legitimateRequest request) :
    ¬ ExternalProofDutyByCanon74 c := by
  intro duty
  rcases duty with ⟨request, requester, requested, legitimate⟩
  exact noneLegitimate request requester requested legitimate

inductive AdditionalNormFamily where | privilege | dispensation

structure RescriptContentCase where
  rescript : SingularAct
  isRescript : rescript.kind = .rescript
  containsPrivilege : ActId → Prop
  containsDispensation : ActId → Prop

inductive AdditionalNormAppliesByCanon75 (c : RescriptContentCase) :
    AdditionalNormFamily → Prop where
  | privilege : c.containsPrivilege c.rescript.identity →
      AdditionalNormAppliesByCanon75 c .privilege
  | dispensation : c.containsDispensation c.rescript.identity →
      AdditionalNormAppliesByCanon75 c .dispensation

/-- Chapter IV contains cc.76-84 (privileges) and Chapter V cc.85-93
(dispensations). The ranges identify additional prescripts to observe;
they do not assert that every individual condition is met. -/
def CanonNumberInAdditionalNormFamily : AdditionalNormFamily → Nat → Prop
  | .privilege, n => 76 ≤ n ∧ n ≤ 84
  | .dispensation, n => 85 ≤ n ∧ n ≤ 93

def AdditionalCanonAppliesByCanon75 (c : RescriptContentCase) (n : Nat) : Prop :=
  ∃ family, AdditionalNormAppliesByCanon75 c family ∧
    CanonNumberInAdditionalNormFamily family n

theorem combined_rescript_uses_both_norm_families
    (c : RescriptContentCase)
    (privilege : c.containsPrivilege c.rescript.identity)
    (dispensation : c.containsDispensation c.rescript.identity) :
    AdditionalNormAppliesByCanon75 c .privilege ∧
      AdditionalNormAppliesByCanon75 c .dispensation :=
  ⟨.privilege privilege, .dispensation dispensation⟩

theorem no_dispensation_content_no_dispensation_norm_route
    (c : RescriptContentCase)
    (absent : ¬ c.containsDispensation c.rescript.identity) :
    ¬ AdditionalNormAppliesByCanon75 c .dispensation := by
  intro applies
  cases applies with
  | dispensation contained => exact absent contained

end CanonLaw.Stage4.RescriptForumAndCrossReference
