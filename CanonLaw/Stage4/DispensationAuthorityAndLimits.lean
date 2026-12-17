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
  proposedAct : SingularAct
  merelyEcclesiastical : VersionId → Prop
  relaxesLawInCase : ActId → VersionId → String → Prop
  identifiedRelaxation : relaxesLawInCase proposedAct.identity law particularCase

structure GrantingAuthorityModel where
  matter : DispensationMatter
  executivePowerHeld : SubjectId → Instant → Prop
  withinCompetence : SubjectId → VersionId → String → Prop
  powerGrantedByLawExplicitly : WitnessId → SubjectId → VersionId → Prop
  powerGrantedByLawImplicitly : WitnessId → SubjectId → VersionId → Prop
  legitimateDelegation : SubjectId → SubjectId → VersionId → Instant → Prop

inductive Canon85GrantingGround (m : GrantingAuthorityModel) : Prop where
  | executive :
      m.executivePowerHeld m.matter.proposedAct.issuer
        m.matter.proposedAct.issuedAt →
      m.withinCompetence m.matter.proposedAct.issuer
        m.matter.law m.matter.particularCase →
      Canon85GrantingGround m
  | explicitLaw (witness : WitnessId) :
      m.powerGrantedByLawExplicitly witness m.matter.proposedAct.issuer
        m.matter.law → Canon85GrantingGround m
  | implicitLaw (witness : WitnessId) :
      m.powerGrantedByLawImplicitly witness m.matter.proposedAct.issuer
        m.matter.law → Canon85GrantingGround m
  | delegation (grantor : SubjectId) :
      m.legitimateDelegation grantor m.matter.proposedAct.issuer
        m.matter.law m.matter.proposedAct.issuedAt →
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
      m.matter.law m.matter.particularCase) :
    GrantableUnderCanon85 m :=
  ⟨ecclesiastical, .executive power competent⟩

theorem legitimate_delegation_grants_separate_canon85_route
    (m : GrantingAuthorityModel) (grantor : SubjectId)
    (ecclesiastical : m.matter.merelyEcclesiastical m.matter.law)
    (delegated : m.legitimateDelegation grantor m.matter.proposedAct.issuer
      m.matter.law m.matter.proposedAct.issuedAt) :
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
  essentiallyConstitutes : VersionId → ConstitutiveTarget → Prop
  proposedRelaxationTouches : ActId → ConstitutiveTarget → Prop

/-- The barred extent is the overlap between an essential constitutive
provision and the content the proposed dispensation would relax. -/
def BarredExtentByCanon86 (c : ConstitutiveLimitCase) : Prop :=
  ∃ target,
    c.essentiallyConstitutes c.authority.matter.law target ∧
    c.proposedRelaxationTouches c.authority.matter.proposedAct.identity target

def GrantableUnderCanons85And86 (c : ConstitutiveLimitCase) : Prop :=
  GrantableUnderCanon85 c.authority ∧ ¬ BarredExtentByCanon86 c

theorem executive_competence_cannot_override_constitutive_limit
    (c : ConstitutiveLimitCase) (target : ConstitutiveTarget)
    (_power : GrantableUnderCanon85 c.authority)
    (essential : c.essentiallyConstitutes c.authority.matter.law target)
    (touched : c.proposedRelaxationTouches
      c.authority.matter.proposedAct.identity target) :
    ¬ GrantableUnderCanons85And86 c := by
  intro grantable
  exact grantable.2 ⟨target, essential, touched⟩

theorem nonconstitutive_extent_preserves_canon85_authority_route
    (c : ConstitutiveLimitCase)
    (power : GrantableUnderCanon85 c.authority)
    (noEssentialOverlap : ∀ target,
      ¬ (c.essentiallyConstitutes c.authority.matter.law target ∧
        c.proposedRelaxationTouches
          c.authority.matter.proposedAct.identity target)) :
    GrantableUnderCanons85And86 c := by
  refine ⟨power, ?_⟩
  intro barred
  rcases barred with ⟨target, essential, touched⟩
  exact noEssentialOverlap target ⟨essential, touched⟩

end CanonLaw.Stage4.DispensationAuthorityAndLimits
