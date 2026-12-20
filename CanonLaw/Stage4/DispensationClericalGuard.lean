import CanonLaw.Stage4.DispensationAuthorityAndLimits

/-! C.89, local witness in
`data/processed/reconciled-candidate-inventory.json`. Ministerial roles are
supplied factual classifications; c.89 requires an express grant for these
roles and does not itself establish general dispensing competence. -/
namespace CanonLaw.Stage4.DispensationClericalGuard

open CanonLaw.Ontology

inductive MinisterialRole where | pastor | presbyter | deacon

structure ClericalDispensationCase where
  authority : DispensationAuthorityAndLimits.GrantingAuthorityModel
  person : PhysicalPersonId
  issuerIsPerson : authority.matter.proposedAct.issuer = .physical person
  facts : FactualModel
  ministerialRole : PhysicalPersonId → MinisterialRole → Instant → Prop
  ordainedRoleCoherent : ∀ p role t,
    ministerialRole p role t → facts.ordainedAt p t
  expressGrant : WitnessId → PhysicalPersonId → VersionId → String → Prop
  expressGrantOperativeAt : WitnessId → Instant → Prop

def HasCanon89Role (c : ClericalDispensationCase) : Prop :=
  ∃ role, c.ministerialRole c.person role
    c.authority.matter.proposedAct.issuedAt

def ExpressDispensingGrant (c : ClericalDispensationCase) : Prop :=
  ∃ witness, c.expressGrant witness c.person c.authority.matter.law
    c.authority.matter.particularCase ∧
    c.expressGrantOperativeAt witness c.authority.matter.proposedAct.issuedAt

/-- An express grant is a necessary additional gate for the specified roles.
It does not bypass the c.85 authority and merely ecclesiastical-law tests. -/
def GrantableWithCanon89Guard (c : ClericalDispensationCase) : Prop :=
  DispensationAuthorityAndLimits.GrantableUnderCanon85 c.authority ∧
    (HasCanon89Role c → ExpressDispensingGrant c)

theorem minister_without_express_grant_cannot_pass_canon89_guard
    (c : ClericalDispensationCase)
    (role : HasCanon89Role c)
    (noExpress : ¬ ExpressDispensingGrant c) :
    ¬ GrantableWithCanon89Guard c := by
  intro grantable
  exact noExpress (grantable.2 role)

theorem implicit_canon85_route_does_not_override_canon89
    (c : ClericalDispensationCase)
    (_implicitPower : DispensationAuthorityAndLimits.GrantableUnderCanon85
      c.authority)
    (role : HasCanon89Role c)
    (noExpress : ¬ ExpressDispensingGrant c) :
    ¬ GrantableWithCanon89Guard c :=
  minister_without_express_grant_cannot_pass_canon89_guard c role noExpress

theorem express_grant_with_canon85_power_passes_role_guard
    (c : ClericalDispensationCase)
    (power : DispensationAuthorityAndLimits.GrantableUnderCanon85
      c.authority)
    (express : ExpressDispensingGrant c) :
    GrantableWithCanon89Guard c :=
  ⟨power, fun _ => express⟩

theorem role_fact_requires_ordination_fact
    (c : ClericalDispensationCase) (role : MinisterialRole)
    (classified : c.ministerialRole c.person role
      c.authority.matter.proposedAct.issuedAt) :
    c.facts.ordainedAt c.person c.authority.matter.proposedAct.issuedAt :=
  c.ordainedRoleCoherent c.person role _ classified

end CanonLaw.Stage4.DispensationClericalGuard
