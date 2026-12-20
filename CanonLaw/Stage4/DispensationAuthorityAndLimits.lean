import CanonLaw.Stage4.AdministrativeActs

/-! Cc.85–86, local witness in
`data/processed/reconciled-candidate-inventory.json`. Granting power and a
law's essential constitutive content are independent; this does not decide
whether any current law or particular act actually has those properties. -/
namespace CanonLaw.Stage4.DispensationAuthorityAndLimits

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

structure DispensationMatter where
  law : VersionId
  particularCase : String
  isParticularCase : String → Prop
  identifiedParticular : isParticularCase particularCase
  proposedAct : SingularAct
  merelyEcclesiastical : VersionId → Prop
  relaxesLawInCase : ActId → VersionId → String → Prop
  identifiedRelaxation : relaxesLawInCase proposedAct.identity law particularCase

structure GrantingAuthorityModel where
  matter : DispensationMatter
  executivePowerHeld : SubjectId → Instant → Prop
  withinCompetence : SubjectId → VersionId → String → Instant → Prop
  powerGrantedByLawExplicitly : WitnessId → SubjectId → VersionId → String → Prop
  powerGrantedByLawImplicitly : WitnessId → SubjectId → VersionId → String → Prop
  grantLawOperativeAt : WitnessId → Instant → Prop
  legitimateDelegation : SubjectId → SubjectId → VersionId → String → Instant → Prop

inductive Canon85GrantingGround (m : GrantingAuthorityModel) : Prop where
  | executive :
      m.executivePowerHeld m.matter.proposedAct.issuer
        m.matter.proposedAct.issuedAt →
      m.withinCompetence m.matter.proposedAct.issuer
        m.matter.law m.matter.particularCase m.matter.proposedAct.issuedAt →
      Canon85GrantingGround m
  | explicitLaw (witness : WitnessId) :
      m.powerGrantedByLawExplicitly witness m.matter.proposedAct.issuer
        m.matter.law m.matter.particularCase →
      m.grantLawOperativeAt witness m.matter.proposedAct.issuedAt →
      Canon85GrantingGround m
  | implicitLaw (witness : WitnessId) :
      m.powerGrantedByLawImplicitly witness m.matter.proposedAct.issuer
        m.matter.law m.matter.particularCase →
      m.grantLawOperativeAt witness m.matter.proposedAct.issuedAt →
      Canon85GrantingGround m
  | delegation (grantor : SubjectId) :
      m.legitimateDelegation grantor m.matter.proposedAct.issuer
        m.matter.law m.matter.particularCase m.matter.proposedAct.issuedAt →
      Canon85GrantingGround m

def GrantableUnderCanon85 (m : GrantingAuthorityModel) : Prop :=
  m.matter.merelyEcclesiastical m.matter.law ∧
    Canon85GrantingGround m

theorem executive_power_within_competence_grants_canon85_route
    (m : GrantingAuthorityModel)
    (ecclesiastical : m.matter.merelyEcclesiastical m.matter.law)
    (power : m.executivePowerHeld m.matter.proposedAct.issuer
      m.matter.proposedAct.issuedAt)
    (competent : m.withinCompetence m.matter.proposedAct.issuer
      m.matter.law m.matter.particularCase m.matter.proposedAct.issuedAt) :
    GrantableUnderCanon85 m :=
  ⟨ecclesiastical, .executive power competent⟩

theorem legitimate_delegation_grants_separate_canon85_route
    (m : GrantingAuthorityModel) (grantor : SubjectId)
    (ecclesiastical : m.matter.merelyEcclesiastical m.matter.law)
    (delegated : m.legitimateDelegation grantor m.matter.proposedAct.issuer
      m.matter.law m.matter.particularCase m.matter.proposedAct.issuedAt) :
    GrantableUnderCanon85 m :=
  ⟨ecclesiastical, .delegation grantor delegated⟩

theorem non_ecclesiastical_law_has_no_canon85_route
    (m : GrantingAuthorityModel)
    (notMerely : ¬ m.matter.merelyEcclesiastical m.matter.law) :
    ¬ GrantableUnderCanon85 m := by
  intro grantable
  exact notMerely grantable.1

inductive ConstitutiveTarget where
  | juridicInstitute (identity : InstitutionId)
  | juridicAct (identity : ActId)
  deriving DecidableEq

structure ConstitutiveLimitCase where
  authority : GrantingAuthorityModel
  essentiallyConstitutes : VersionId → ConstitutiveTarget → String → Prop
  proposedRelaxationTouches : ActId → ConstitutiveTarget → String → Prop

/-- The barred extent is the overlap between an essential constitutive
provision and the content the proposed dispensation would relax. -/
def BarredExtentByCanon86 (c : ConstitutiveLimitCase) : Prop :=
  ∃ target content,
    c.essentiallyConstitutes c.authority.matter.law target content ∧
    c.proposedRelaxationTouches c.authority.matter.proposedAct.identity target content

def GrantableUnderCanons85And86 (c : ConstitutiveLimitCase) : Prop :=
  GrantableUnderCanon85 c.authority ∧ ¬ BarredExtentByCanon86 c

theorem executive_competence_cannot_override_constitutive_limit
    (c : ConstitutiveLimitCase) (target : ConstitutiveTarget) (content : String)
    (_power : GrantableUnderCanon85 c.authority)
    (essential : c.essentiallyConstitutes c.authority.matter.law target content)
    (touched : c.proposedRelaxationTouches
      c.authority.matter.proposedAct.identity target content) :
    ¬ GrantableUnderCanons85And86 c := by
  intro grantable
  exact grantable.2 ⟨target, content, essential, touched⟩

theorem nonconstitutive_extent_preserves_canon85_authority_route
    (c : ConstitutiveLimitCase)
    (power : GrantableUnderCanon85 c.authority)
    (noEssentialOverlap : ∀ target content,
      ¬ (c.essentiallyConstitutes c.authority.matter.law target content ∧
        c.proposedRelaxationTouches
          c.authority.matter.proposedAct.identity target content)) :
    GrantableUnderCanons85And86 c := by
  refine ⟨power, ?_⟩
  intro barred
  rcases barred with ⟨target, content, essential, touched⟩
  exact noEssentialOverlap target content ⟨essential, touched⟩

end CanonLaw.Stage4.DispensationAuthorityAndLimits
