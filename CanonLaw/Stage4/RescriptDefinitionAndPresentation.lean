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

/-- C.59 §2 names grants of permission and grants of favors by word
of mouth. Permission need not be defined through an oral-favor record. -/
inductive PrescriptExtensionGrantKind where | permission | oralFavor

structure PrescriptExtensionCase where
  grant : ActId
  kind : PrescriptExtensionGrantKind
  permissionGranted : ActId → Prop
  oralFavorGranted : ActId → Prop
  rescriptPrescript : CanonId
  isRescriptPrescript : CanonId → Prop
  otherwiseEvident : CanonId → ActId → Prop

def QualifiesForPrescriptExtension (c : PrescriptExtensionCase) : Prop :=
  match c.kind with
  | .permission => c.permissionGranted c.grant
  | .oralFavor => c.oralFavorGranted c.grant

inductive RescriptPrescriptExtendsByCanon59p2
    (c : PrescriptExtensionCase) : Prop where
  | default :
      QualifiesForPrescriptExtension c →
      c.isRescriptPrescript c.rescriptPrescript →
      ¬ c.otherwiseEvident c.rescriptPrescript c.grant →
      RescriptPrescriptExtendsByCanon59p2 c

theorem express_or_evident_exception_blocks_canon59_extension
    (c : PrescriptExtensionCase)
    (exception : c.otherwiseEvident c.rescriptPrescript c.grant) :
    ¬ RescriptPrescriptExtendsByCanon59p2 c := by
  intro route
  cases route with
  | default _ _ noException => exact noException exception

inductive RescriptError where
  | beneficiaryName | issuerName | residencePlace | matterDescription
  deriving DecidableEq

structure HarmlessRescriptErrorCase where
  rescript : SingularAct
  isRescript : rescript.kind = .rescript
  errors : List RescriptError
  atLeastOneError : errors ≠ []
  ordinary : SubjectId
  actualError : RescriptError → ActId → Prop
  errorsSound : ∀ e, e ∈ errors → actualError e rescript.identity
  competentOrdinary : SubjectId → ActId → Prop
  ordinaryNoDoubtAboutPerson : SubjectId → ActId → SubjectId → Prop
  ordinaryNoDoubtAboutMatter : SubjectId → ActId → Prop

inductive ProtectedFromListedErrorsByCanon66
    (c : HarmlessRescriptErrorCase) : Prop where
  | noDoubt :
      c.competentOrdinary c.ordinary c.rescript.identity →
      c.ordinaryNoDoubtAboutPerson c.ordinary c.rescript.identity c.rescript.beneficiary →
      c.ordinaryNoDoubtAboutPerson c.ordinary c.rescript.identity c.rescript.issuer →
      c.ordinaryNoDoubtAboutMatter c.ordinary c.rescript.identity →
      ProtectedFromListedErrorsByCanon66 c

theorem multiple_listed_errors_do_not_invalidate_without_doubt
    (c : HarmlessRescriptErrorCase)
    (competent : c.competentOrdinary c.ordinary c.rescript.identity)
    (beneficiaryClear : c.ordinaryNoDoubtAboutPerson c.ordinary c.rescript.identity c.rescript.beneficiary)
    (issuerClear : c.ordinaryNoDoubtAboutPerson c.ordinary c.rescript.identity c.rescript.issuer)
    (matterClear : c.ordinaryNoDoubtAboutMatter c.ordinary c.rescript.identity) :
    ProtectedFromListedErrorsByCanon66 c :=
  .noDoubt competent beneficiaryClear issuerClear matterClear

theorem doubt_about_matter_blocks_canon66_protection_route
    (c : HarmlessRescriptErrorCase)
    (doubt : ¬ c.ordinaryNoDoubtAboutMatter c.ordinary c.rescript.identity) :
    ¬ ProtectedFromListedErrorsByCanon66 c := by
  intro route
  cases route with
  | noDoubt _ _ _ clear => exact doubt clear

structure ApostolicRescriptPresentationCase where
  timing : RescriptTimingCase
  apostolicSee : SubjectId
  apostolicIssuer : timing.rescript.issuer = apostolicSee
  isApostolicSee : SubjectId → Prop
  identifiedSee : isApostolicSee apostolicSee
  obtainer : SubjectId
  obtainedBy : ActId → SubjectId → Prop
  identifiedObtainer : obtainedBy timing.rescript.identity obtainer
  obtainerOrdinary : SubjectId
  ordinaryOf : SubjectId → SubjectId → Prop
  identifiedOrdinary : ordinaryOf obtainer obtainerOrdinary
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
      PresentationDutyByCanon68 c c.obtainerOrdinary

theorem public_matter_triggers_presentation_to_obtainer_ordinary
    (c : ApostolicRescriptPresentationCase)
    (noExecutor : c.timing.executor = none)
    (publicMatter : c.concernsPublicMatter c.timing.rescript.identity) :
    PresentationDutyByCanon68 c c.obtainerOrdinary :=
  .required noExecutor (Or.inr (Or.inl publicMatter))

theorem no_listed_presentation_trigger_no_canon68_duty
    (c : ApostolicRescriptPresentationCase)
    (noLetter : ¬ c.letterPrescribesPresentation c.timing.rescript.identity)
    (notPublic : ¬ c.concernsPublicMatter c.timing.rescript.identity)
    (noVerification : ¬ c.conditionsNeedVerification c.timing.rescript.identity) :
    ¬ PresentationDutyByCanon68 c c.obtainerOrdinary := by
  intro duty
  cases duty with
  | required _ grounds =>
      rcases grounds with h | h | h
      · exact noLetter h
      · exact notPublic h
      · exact noVerification h

end CanonLaw.Stage4.RescriptDefinitionAndPresentation
