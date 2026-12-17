import CanonLaw.Stage4.PrivilegeGrantAndPossession

/-! C.35 with its express c.76 §1 qualification, local witness in
`data/processed/reconciled-candidate-inventory.json`. Issuing a singular
administrative act and granting a privilege are distinct permissions. -/
namespace CanonLaw.Stage4.AdministrativeIssuance

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

structure AdministrativeIssueCase where
  act : SingularAct
  executivePowerAt : SubjectId → Instant → Prop
  withinCompetenceForAct : SubjectId → ActId → Prop

inductive MayIssueByCanon35 (c : AdministrativeIssueCase) : Prop where
  | executive :
      c.executivePowerAt c.act.issuer c.act.issuedAt →
      c.withinCompetenceForAct c.act.issuer c.act.identity →
      MayIssueByCanon35 c

theorem executive_within_competence_may_issue_singular_act
    (c : AdministrativeIssueCase)
    (power : c.executivePowerAt c.act.issuer c.act.issuedAt)
    (competent : c.withinCompetenceForAct c.act.issuer c.act.identity) :
    MayIssueByCanon35 c :=
  .executive power competent

theorem executive_power_without_act_competence_does_not_suffice
    (c : AdministrativeIssueCase)
    (noCompetence : ¬ c.withinCompetenceForAct c.act.issuer c.act.identity) :
    ¬ MayIssueByCanon35 c := by
  intro route
  cases route with
  | executive _ competent => exact noCompetence competent

structure PrivilegeIssuanceCase where
  issue : AdministrativeIssueCase
  privilege : PrivilegeGrantAndPossession.PrivilegeGrantCase
  sameAct : issue.act = privilege.act

theorem canon35_issuance_does_not_override_canon76_grant_limit
    (c : PrivilegeIssuanceCase)
    (_mayIssue : MayIssueByCanon35 c.issue)
    (notLegislator : ¬ c.privilege.legislator c.privilege.act.issuer)
    (noGrant : ∀ lawgiver,
      ¬ c.privilege.legislatorGrantedPrivilegePower
        lawgiver c.privilege.act.issuer) :
    ¬ PrivilegeGrantAndPossession.AuthorizedPrivilegeGrantByCanon76p1
      c.privilege :=
  PrivilegeGrantAndPossession.executive_power_alone_does_not_supply_privilege_grant_route
    c.privilege notLegislator noGrant

end CanonLaw.Stage4.AdministrativeIssuance
