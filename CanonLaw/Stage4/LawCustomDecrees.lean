import CanonLaw.Core.Standards

/-! Local witness scope: CIC 1983 cc.1–34. This module represents selected
normative prerequisites; it does not decide which legislative text is in force. -/
namespace CanonLaw.Stage4.LawCustomDecrees

open CanonLaw.Ontology

structure LawRecord where
  provision : ProvisionId
  promulgated : Prop
  expresslyRetroactive : Prop
  bindsImmediately : Prop
  alternatePromulgationPrescribed : Prop

def establishedByPromulgation (law : LawRecord) : Prop := law.promulgated
def pastDirected (law : LawRecord) : Prop := law.expresslyRetroactive

theorem promulgation_does_not_imply_retroactivity :
    ∃ promulgated retroactive : Prop, promulgated ∧ ¬ retroactive := by
  exact ⟨True, False, trivial, id⟩

structure CustomRecord where
  communityCapable : Prop
  intendsLaw : Prop
  reasonable : Prop
  contraryDivineLaw : Prop
  expresslyReprobated : Prop
  legislatorApproval : Prop
  completedThirtyYears : Prop

/-- Necessary formation conditions for cc.23–26. The further conditions for
particular classes of custom and legislative approval remain distinct. -/
def customFormationGround (c : CustomRecord) : Prop :=
  c.communityCapable ∧ c.intendsLaw ∧ c.reasonable ∧
  ¬ c.contraryDivineLaw ∧ ¬ c.expresslyReprobated

def contraryOrBeyondDurationGround (c : CustomRecord) : Prop :=
  c.legislatorApproval ∨ c.completedThirtyYears

theorem duration_cannot_cure_divine_conflict (c : CustomRecord)
    (conflict : c.contraryDivineLaw) : ¬ customFormationGround c := by
  intro h
  exact h.2.2.2.1 conflict

theorem intention_is_necessary (c : CustomRecord)
    (h : customFormationGround c) : c.intendsLaw := h.2.1

inductive DecreeKind where | generalLegislative | generalExecutory | instruction
  deriving Repr, DecidableEq

structure DecreeRecord where
  kind : DecreeKind
  issuerLegislator : Prop
  issuerExecutive : Prop
  expressLegislativeGrant : Prop
  withinCompetence : Prop
  underlyingLawInForce : Prop
  contraryToUnderlyingLaw : Prop

def generalLegislativeIssueGround (d : DecreeRecord) : Prop :=
  d.kind = .generalLegislative ∧
    (d.issuerLegislator ∨ (d.issuerExecutive ∧ d.expressLegislativeGrant))

def executoryForceGround (d : DecreeRecord) : Prop :=
  d.kind = .generalExecutory ∧ d.issuerExecutive ∧
  d.withinCompetence ∧ d.underlyingLawInForce ∧
  ¬ d.contraryToUnderlyingLaw

theorem executive_alone_cannot_issue_legislative_decree (d : DecreeRecord)
    (noLegislator : ¬ d.issuerLegislator)
    (noGrant : ¬ d.expressLegislativeGrant) :
    ¬ generalLegislativeIssueGround d := by
  intro h
  cases h.2 with
  | inl h => exact noLegislator h
  | inr h => exact noGrant h.2

theorem executory_contrariety_blocks_force (d : DecreeRecord)
    (contrary : d.contraryToUnderlyingLaw) :
    ¬ executoryForceGround d := by
  intro h
  exact h.2.2.2.2 contrary

end CanonLaw.Stage4.LawCustomDecrees
