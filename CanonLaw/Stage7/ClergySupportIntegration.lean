import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon281
import CanonLaw.BookV.Canon1274

/-! Stage 7 Book II/V bridge for clergy support. Canon 1274's diocesan
institutional duty and c.281's individual cleric remuneration/social-support
rights remain different legal effects on a shared diocese/cleric case. -/
namespace CanonLaw.Stage7.ClergySupportIntegration

open CanonLaw.Ontology

structure ClergySupportCase where
  diocese : JurisdictionId
  cleric : PhysicalPersonId
  supportPeriod : EventId
  noAlternativeProvision : Bool
  clericStatus : Bool
  dedicatedToEcclesialMinistry : Bool
  illnessIncapacityOrOldAge : Bool

def SupportInstituteDutyByCanon1274 (c : ClergySupportCase) : Bool :=
  CanonLaw.BookV.Canon1274.diocesanClergySupportInstituteDuty
    true c.noAlternativeProvision

def RemunerationRightByCanon281 (c : ClergySupportCase) : Bool :=
  CanonLaw.BookII.Canon281.remunerationRight c.clericStatus
    c.dedicatedToEcclesialMinistry

def SocialSupportRightByCanon281 (c : ClergySupportCase) : Bool :=
  CanonLaw.BookII.Canon281.clericSocialSupportRight c.clericStatus
    c.illnessIncapacityOrOldAge

/-- The institutional provision duty and an individual cleric's remuneration
right can both hold for the same support period. -/
theorem institute_duty_and_cleric_remuneration_right_coexist
    (c : ClergySupportCase)
    (noAlternative : c.noAlternativeProvision = true)
    (cleric : c.clericStatus = true)
    (dedicated : c.dedicatedToEcclesialMinistry = true) :
    SupportInstituteDutyByCanon1274 c = true ∧
      RemunerationRightByCanon281 c = true := by
  simp [SupportInstituteDutyByCanon1274,
    CanonLaw.BookV.Canon1274.diocesanClergySupportInstituteDuty,
    RemunerationRightByCanon281,
    CanonLaw.BookII.Canon281.remunerationRight, noAlternative, cleric,
    dedicated]

/-- An alternative support arrangement removes the c.1274 default
institutional duty without removing the c.281 individual remuneration right. -/
theorem alternative_arrangement_does_not_remove_remuneration_right
    (c : ClergySupportCase)
    (alternative : c.noAlternativeProvision = false)
    (cleric : c.clericStatus = true)
    (dedicated : c.dedicatedToEcclesialMinistry = true) :
    SupportInstituteDutyByCanon1274 c = false ∧
      RemunerationRightByCanon281 c = true := by
  simp [SupportInstituteDutyByCanon1274,
    CanonLaw.BookV.Canon1274.diocesanClergySupportInstituteDuty,
    RemunerationRightByCanon281,
    CanonLaw.BookII.Canon281.remunerationRight, alternative, cleric,
    dedicated]

/-- Social assistance remains its own condition, separate from remuneration. -/
theorem remuneration_does_not_imply_social_assistance_condition
    (c : ClergySupportCase)
    (cleric : c.clericStatus = true)
    (dedicated : c.dedicatedToEcclesialMinistry = true)
    (noNeedCondition : c.illnessIncapacityOrOldAge = false) :
    RemunerationRightByCanon281 c = true ∧
      SocialSupportRightByCanon281 c = false := by
  simp [RemunerationRightByCanon281,
    CanonLaw.BookII.Canon281.remunerationRight,
    SocialSupportRightByCanon281,
    CanonLaw.BookII.Canon281.clericSocialSupportRight, cleric, dedicated,
    noNeedCondition]

/-- Concrete joint support case. -/
theorem clergy_support_positive_case :
    let c : ClergySupportCase := {
      diocese := ⟨"diocese-3"⟩
      cleric := ⟨"cleric-2"⟩
      supportPeriod := ⟨"support-period-1"⟩
      noAlternativeProvision := true
      clericStatus := true
      dedicatedToEcclesialMinistry := true
      illnessIncapacityOrOldAge := true
    }
    SupportInstituteDutyByCanon1274 c = true ∧
      RemunerationRightByCanon281 c = true ∧
      SocialSupportRightByCanon281 c = true := by
  decide

end CanonLaw.Stage7.ClergySupportIntegration
