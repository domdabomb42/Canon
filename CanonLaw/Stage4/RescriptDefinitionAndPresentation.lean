import CanonLaw.Stage4.AdministrativeIssuance
import CanonLaw.Stage4.RescriptForumAndCrossReference

/-! Cc.59, 66 and 68, local witness in
`data/processed/reconciled-candidate-inventory.json`. Rescript identity,
oral extensions, harmless naming errors and presentation duties remain
separate from a general judgment of rescript validity. -/
namespace CanonLaw.Stage4.RescriptDefinitionAndPresentation

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs
open CanonLaw.Stage4.AdministrativeIssuance

inductive GrantedFavorKind where | privilege | dispensation | otherFavor

structure RescriptDefinitionCase where
  issuance : AdministrativeIssuance.AdministrativeIssueCase
  request : ActId
  requester : SubjectId
  requested : ActId → ActId → SubjectId → Prop
  favorKind : GrantedFavorKind
  grants : ActId → GrantedFavorKind → Prop

inductive IsCanon59WrittenRescript (c : RescriptDefinitionCase) : Prop where
  | atRequest :
      c.issuance.act.kind = .rescript →
      MayIssueByCanon35 c.issuance →
      c.issuance.act.written →
      c.requested c.request c.issuance.act.identity c.requester →
      c.grants c.issuance.act.identity c.favorKind →
      IsCanon59WrittenRescript c

theorem written_competent_requested_favor_is_canon59_rescript
    (c : RescriptDefinitionCase)
    (kind : c.issuance.act.kind = .rescript)
    (authority : AdministrativeIssuance.MayIssueByCanon35 c.issuance)
    (written : c.issuance.act.written)
    (request : c.requested c.request c.issuance.act.identity c.requester)
    (grant : c.grants c.issuance.act.identity c.favorKind) :
    IsCanon59WrittenRescript c :=
  .atRequest kind authority written request grant

theorem unwritten_act_is_not_canon59_written_rescript
    (c : RescriptDefinitionCase) (unwritten : ¬ c.issuance.act.written) :
    ¬ IsCanon59WrittenRescript c := by
  intro rescript
  cases rescript with
  | atRequest _ _ written _ _ => exact unwritten written

inductive OralGrantKind where | permission | favor

structure OralPrescriptCase where
  grant : RescriptForumAndCrossReference.OralFavorCase
  kind : OralGrantKind
  rescriptPrescript : CanonId
  isRescriptPrescript : CanonId → Prop
  otherwiseEvident : CanonId → ActId → Prop

inductive RescriptPrescriptExtendsToOralGrantByCanon59p2
    (c : OralPrescriptCase) : Prop where
  | default :
      c.isRescriptPrescript c.rescriptPrescript →
      ¬ c.otherwiseEvident c.rescriptPrescript c.grant.favor →
      RescriptPrescriptExtendsToOralGrantByCanon59p2 c

theorem express_or_evident_exception_blocks_canon59_oral_extension
    (c : OralPrescriptCase)
    (exception : c.otherwiseEvident c.rescriptPrescript c.grant.favor) :
    ¬ RescriptPrescriptExtendsToOralGrantByCanon59p2 c := by
  intro route
  cases route with
  | default _ noException => exact noException exception

inductive RescriptError where
  | beneficiaryName | issuerName | residencePlace | matterDescription
  deriving DecidableEq

structure HarmlessRescriptErrorCase where
  rescript : SingularAct
  isRescript : rescript.kind = .rescript
  errors : List RescriptError
  atLeastOneError : errors ≠ []
  ordinary : SubjectId
  ordinaryNoDoubtAboutPerson : SubjectId → ActId → Prop
  ordinaryNoDoubtAboutMatter : SubjectId → ActId → Prop

inductive ProtectedFromListedErrorsByCanon66
    (c : HarmlessRescriptErrorCase) : Prop where
  | noDoubt :
      c.ordinaryNoDoubtAboutPerson c.ordinary c.rescript.identity →
      c.ordinaryNoDoubtAboutMatter c.ordinary c.rescript.identity →
      ProtectedFromListedErrorsByCanon66 c

theorem multiple_listed_errors_do_not_invalidate_without_doubt
    (c : HarmlessRescriptErrorCase)
    (personClear : c.ordinaryNoDoubtAboutPerson c.ordinary c.rescript.identity)
    (matterClear : c.ordinaryNoDoubtAboutMatter c.ordinary c.rescript.identity) :
    ProtectedFromListedErrorsByCanon66 c :=
  .noDoubt personClear matterClear

theorem doubt_about_matter_blocks_canon66_protection_route
    (c : HarmlessRescriptErrorCase)
    (doubt : ¬ c.ordinaryNoDoubtAboutMatter c.ordinary c.rescript.identity) :
    ¬ ProtectedFromListedErrorsByCanon66 c := by
  intro route
  cases route with
  | noDoubt _ clear => exact doubt clear

structure ApostolicRescriptPresentationCase where
  timing : RescriptTimingCase
  apostolicSee : SubjectId
  apostolicIssuer : timing.rescript.issuer = apostolicSee
  beneficiaryOrdinary : SubjectId
  ordinaryOf : SubjectId → SubjectId → Prop
  identifiedOrdinary : ordinaryOf timing.rescript.beneficiary beneficiaryOrdinary
  letterPrescribesPresentation : ActId → Prop
  concernsPublicMatter : ActId → Prop
  conditionsNeedVerification : ActId → Prop

inductive PresentationDutyByCanon68
    (c : ApostolicRescriptPresentationCase) : SubjectId → Prop where
  | required :
      c.timing.executor = none →
      (c.letterPrescribesPresentation c.timing.rescript.identity ∨
       c.concernsPublicMatter c.timing.rescript.identity ∨
       c.conditionsNeedVerification c.timing.rescript.identity) →
      PresentationDutyByCanon68 c c.beneficiaryOrdinary

theorem public_matter_triggers_presentation_to_beneficiary_ordinary
    (c : ApostolicRescriptPresentationCase)
    (noExecutor : c.timing.executor = none)
    (publicMatter : c.concernsPublicMatter c.timing.rescript.identity) :
    PresentationDutyByCanon68 c c.beneficiaryOrdinary :=
  .required noExecutor (Or.inr (Or.inl publicMatter))

theorem no_listed_presentation_trigger_no_canon68_duty
    (c : ApostolicRescriptPresentationCase)
    (noLetter : ¬ c.letterPrescribesPresentation c.timing.rescript.identity)
    (notPublic : ¬ c.concernsPublicMatter c.timing.rescript.identity)
    (noVerification : ¬ c.conditionsNeedVerification c.timing.rescript.identity) :
    ¬ PresentationDutyByCanon68 c c.beneficiaryOrdinary := by
  intro duty
  cases duty with
  | required _ grounds =>
      rcases grounds with h | h | h
      · exact noLetter h
      · exact notPublic h
      · exact noVerification h

end CanonLaw.Stage4.RescriptDefinitionAndPresentation
