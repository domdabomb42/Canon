import CanonLaw.Stage4.LawPromulgationAndForce

/-! Cc.29–34, local witnesses in
`data/processed/reconciled-candidate-inventory.json`. Legislative general
decrees, executory general decrees, and instructions have distinct issuers,
recipients and effects. The classification of a text as contrary to a law
is an explicit contextual premise, not a Boolean inference from its name. -/
namespace CanonLaw.Stage4.GeneralDecreesAndInstructions

open CanonLaw.Ontology
open CanonLaw.Stage4.LawPromulgationAndForce

structure LegislativeDecreeCase where
  facts : CoherentFacts
  decree : Act
  occurrence : Event
  coherentAct : actCoherent facts decree
  coherentEvent : eventCoherent facts occurrence
  sameEvent : decree.event = occurrence.id
  decreeVersion : VersionId
  issuer : SubjectId
  actualIssuer : facts.facts.participant decree.id issuer .actor
  community : InstitutionId
  communalPrescript : ActId → InstitutionId → Prop
  prescribedForCommunity : communalPrescript decree.id community
  canReceiveLaw : InstitutionId → Prop
  /-- Legislator competent for the identified decree and community. -/
  legislatorFor : SubjectId → InstitutionId → ActId → Prop
  hasOnlyExecutivePower : SubjectId → Prop
  legislativeGrant : Option VersionId
  grantIssuedBy : VersionId → SubjectId → Prop
  expresslyGrantsInParticularCase : VersionId → SubjectId → ActId → Prop
  grantAccordingToLaw : VersionId → ActId → Prop
  conditionsInGrantObserved : VersionId → ActId → Prop

inductive AuthorizedToIssueByCanons29and30
    (c : LegislativeDecreeCase) : Prop where
  | legislator : c.legislatorFor c.issuer c.community c.decree.id →
      ¬ c.hasOnlyExecutivePower c.issuer →
      AuthorizedToIssueByCanons29and30 c
  | expressExecutiveGrant (grant : VersionId) (grantor : SubjectId) :
      c.hasOnlyExecutivePower c.issuer →
      c.grantIssuedBy grant grantor →
      c.legislatorFor grantor c.community c.decree.id →
      c.expresslyGrantsInParticularCase grant c.issuer c.decree.id →
      c.grantAccordingToLaw grant c.decree.id →
      c.conditionsInGrantObserved grant c.decree.id →
      AuthorizedToIssueByCanons29and30 c

def LawProperByCanon29 (c : LegislativeDecreeCase) : Prop :=
  c.canReceiveLaw c.community ∧ AuthorizedToIssueByCanons29and30 c

theorem canon29_proper_legislative_decree_requires_community_capable_of_receiving_law
    (c : LegislativeDecreeCase) (proper : LawProperByCanon29 c) :
    c.canReceiveLaw c.community := proper.1

theorem executive_without_express_grant_cannot_issue_canon29_law
    (c : LegislativeDecreeCase)
    (executiveOnly : c.hasOnlyExecutivePower c.issuer)
    (noGrant : ∀ grant, ¬ c.expresslyGrantsInParticularCase grant c.issuer c.decree.id) :
    ¬ LawProperByCanon29 c := by
  intro ⟨_, authorized⟩
  cases authorized with
  | legislator _ notExecutiveOnly => exact notExecutiveOnly executiveOnly
  | expressExecutiveGrant grant _ _ _ _ express _ _ => exact noGrant grant express

theorem executive_grant_requires_observed_conditions
    (c : LegislativeDecreeCase)
    (executiveOnly : c.hasOnlyExecutivePower c.issuer)
    (law : LawProperByCanon29 c) :
    ∃ grant grantor, c.grantIssuedBy grant grantor ∧
      c.legislatorFor grantor c.community c.decree.id ∧
      c.expresslyGrantsInParticularCase grant c.issuer c.decree.id ∧
      c.grantAccordingToLaw grant c.decree.id ∧
      c.conditionsInGrantObserved grant c.decree.id := by
  rcases law with ⟨_, authorized⟩
  cases authorized with
  | legislator _ notExecutiveOnly => exact False.elim (notExecutiveOnly executiveOnly)
  | expressExecutiveGrant grant grantor _ issued competent express lawful observed =>
    exact ⟨grant, grantor, issued, competent, express, lawful, observed⟩

inductive ExecutoryPurpose where | determinesApplication | urgesObservance
  deriving DecidableEq

/-- Proposed executory decree, with no assumption of actual issuance or
    publication. C.31 §1 concerns competence/permission for this act. -/
structure ExecutoryDecreeAuthorization where
  decree : ActId
  issuer : SubjectId
  law : VersionId
  executivePower : SubjectId → Prop
  withinCompetence : SubjectId → ActId → Prop
  determinesMethod : ActId → VersionId → Prop
  urgesCompliance : ActId → VersionId → Prop

def MayIssueExecutoryDecreeByCanon31p1 (c : ExecutoryDecreeAuthorization) : Prop :=
  c.executivePower c.issuer ∧ c.withinCompetence c.issuer c.decree ∧
    (c.determinesMethod c.decree c.law ∨ c.urgesCompliance c.decree c.law)

structure ExecutoryDecreeCase where
  facts : CoherentFacts
  decree : Act
  occurrence : Event
  coherentAct : actCoherent facts decree
  coherentEvent : eventCoherent facts occurrence
  sameEvent : decree.event = occurrence.id
  version : VersionId
  issuer : SubjectId
  actualIssuer : facts.facts.participant decree.id issuer .actor
  law : VersionId
  purpose : ExecutoryPurpose
  refersTo : ActId → VersionId → Prop
  relevantLaw : refersTo decree.id law
  determinesMethod : ActId → VersionId → Prop
  urgesCompliance : ActId → VersionId → Prop
  purposeCoherent : match purpose with
    | .determinesApplication => determinesMethod decree.id law
    | .urgesObservance => urgesCompliance decree.id law
  executivePower : SubjectId → Prop
  withinCompetence : SubjectId → ActId → Prop
  bindsUnderLaw : VersionId → SubjectId → Instant → Prop
  decreeOperativeAt : ActId → Instant → Prop
  conflictsWithLaw : ActId → VersionId → String → Prop
  prescribes : ActId → String → Prop
  promulgation : Canon8Case
  sameVersion : promulgation.version = version
  explicitRevocation : ActId → ActId → Prop
  implicitRevocation : ActId → ActId → Prop
  revokerCompetent : ActId → Prop
  revocationAct : Option ActId
  lawCeased : VersionId → Prop
  issuerPowerExpired : SubjectId → Prop
  expressExpiryClause : VersionId → Prop

def ExecutoryDecreeCase.authorization (c : ExecutoryDecreeCase) :
    ExecutoryDecreeAuthorization :=
  ⟨c.decree.id, c.issuer, c.law, c.executivePower, c.withinCompetence,
    c.determinesMethod, c.urgesCompliance⟩

def IssuableByCanon31p1 (c : ExecutoryDecreeCase) : Prop :=
  MayIssueExecutoryDecreeByCanon31p1 c.authorization

theorem executive_power_within_competence_can_issue_executory_decree
    (c : ExecutoryDecreeCase)
    (power : c.executivePower c.issuer)
    (competence : c.withinCompetence c.issuer c.decree.id) :
    IssuableByCanon31p1 c := by
  refine ⟨power, competence, ?_⟩
  cases h : c.purpose with
  | determinesApplication => exact Or.inl (by simpa [h, ExecutoryDecreeCase.authorization] using c.purposeCoherent)
  | urgesObservance => exact Or.inr (by simpa [h, ExecutoryDecreeCase.authorization] using c.purposeCoherent)

theorem outside_competence_blocks_executory_decree_issuance
    (c : ExecutoryDecreeCase)
    (outside : ¬ c.withinCompetence c.issuer c.decree.id) :
    ¬ IssuableByCanon31p1 c :=
  fun issuance => outside issuance.2.1

/-- An issued executory decree must follow c.8's promulgation and vacatio
    requirements even before publication is performed. -/
def MustFollowCanon8ByCanon31p2 (c : ExecutoryDecreeAuthorization)
    (issued : ActId → Prop) : Prop :=
  MayIssueExecutoryDecreeByCanon31p1 c ∧ issued c.decree

theorem issued_executory_decree_requires_canon8
    (c : ExecutoryDecreeAuthorization) (issued : ActId → Prop)
    (permission : MayIssueExecutoryDecreeByCanon31p1 c)
    (actualIssue : issued c.decree) :
    MustFollowCanon8ByCanon31p2 c issued := ⟨permission, actualIssue⟩

def ForceBeginsByCanon31p2 (c : ExecutoryDecreeCase)
    (t : Instant) : Prop :=
  IssuableByCanon31p1 c ∧ ForceBeginsByCanon8 c.promulgation t

theorem promulgated_executory_decree_begins_with_canon8_term
    (c : ExecutoryDecreeCase) (t : Instant)
    (competence : IssuableByCanon31p1 c)
    (term : ForceBeginsByCanon8 c.promulgation t) :
    ForceBeginsByCanon31p2 c t :=
  ⟨competence, term⟩

theorem unpromulgated_executory_decree_has_no_canon31_force
    (c : ExecutoryDecreeCase) (t : Instant)
    (unpromulgated : ¬ PromulgatedByCanon8 c.promulgation) :
    ¬ ForceBeginsByCanon31p2 c t := by
  intro ⟨_, began⟩
  have inForce : InForceByCanon8 c.promulgation t :=
    ⟨t, began, Nat.le_refl _⟩
  exact unpublished_version_has_no_canon8_force_route
    c.promulgation unpromulgated t inForce

def ObligedByCanon32 (c : ExecutoryDecreeCase)
    (person : SubjectId) (time : Instant) : Prop :=
  (∃ start, ForceBeginsByCanon31p2 c start ∧ start.tick ≤ time.tick) ∧
  c.bindsUnderLaw c.law person time ∧
  c.decreeOperativeAt c.decree.id time

/-- A contrary ordinance has no force; a compatible ordinance cannot
derogate from its parent law by virtue of this decree alone. -/
def ClauseEligibleByCanon33p1 (c : ExecutoryDecreeCase)
    (clause : String) : Prop :=
  c.prescribes c.decree.id clause ∧
  ¬ c.conflictsWithLaw c.decree.id c.law clause

inductive CeasedByCanon33p2 (c : ExecutoryDecreeCase) : Prop where
  | explicit (act : ActId) : c.revocationAct = some act →
      c.revokerCompetent act → c.explicitRevocation act c.decree.id →
      CeasedByCanon33p2 c
  | implicit (act : ActId) : c.revocationAct = some act →
      c.revokerCompetent act → c.implicitRevocation act c.decree.id →
      CeasedByCanon33p2 c
  | parentLawCeased : c.lawCeased c.law → CeasedByCanon33p2 c
  | expressIssuerExpiry : c.issuerPowerExpired c.issuer →
      c.expressExpiryClause c.version → CeasedByCanon33p2 c

theorem decree_binds_only_person_bound_by_parent_law
    (c : ExecutoryDecreeCase) (person : SubjectId) (time : Instant)
    (notBound : ¬ c.bindsUnderLaw c.law person time) :
    ¬ ObligedByCanon32 c person time :=
  fun obligation => notBound obligation.2.1

theorem nonoperative_decree_does_not_bind_by_canon32
    (c : ExecutoryDecreeCase) (person : SubjectId) (time : Instant)
    (nonoperative : ¬ c.decreeOperativeAt c.decree.id time) :
    ¬ ObligedByCanon32 c person time :=
  fun obligation => nonoperative obligation.2.2

theorem contrary_executory_clause_has_no_force
    (c : ExecutoryDecreeCase) (clause : String)
    (contrary : c.conflictsWithLaw c.decree.id c.law clause) :
    ¬ ClauseEligibleByCanon33p1 c clause :=
  fun force => force.2 contrary

theorem issuer_expiry_alone_does_not_end_executory_decree
    (c : ExecutoryDecreeCase)
    (noRevocation : c.revocationAct = none)
    (lawStillOperative : ¬ c.lawCeased c.law)
    (noExpiryClause : ¬ c.expressExpiryClause c.version)
    (_expiry : c.issuerPowerExpired c.issuer) :
    ¬ CeasedByCanon33p2 c := by
  intro ceased
  cases ceased with
  | explicit act selected _ _ => rw [noRevocation] at selected; cases selected
  | implicit act selected _ _ => rw [noRevocation] at selected; cases selected
  | parentLawCeased h => exact lawStillOperative h
  | expressIssuerExpiry _ h => exact noExpiryClause h

structure InstructionCase where
  facts : CoherentFacts
  instruction : Act
  occurrence : Event
  coherentAct : actCoherent facts instruction
  coherentEvent : eventCoherent facts occurrence
  sameEvent : instruction.event = occurrence.id
  issuer : SubjectId
  actualIssuer : facts.facts.participant instruction.id issuer .actor
  law : VersionId
  explains : ActId → VersionId → Prop
  determinesMethod : ActId → VersionId → Prop
  executivePower : SubjectId → Prop
  withinCompetence : SubjectId → ActId → Prop
  dutyToExecuteLaw : SubjectId → VersionId → Prop
  ordinance : ActId → String → Prop
  irreconcilableWithLaw : ActId → VersionId → String → Prop
  revocationAct : Option ActId
  explicitlyRevokes : ActId → ActId → Prop
  implicitlyRevokes : ActId → ActId → Prop
  issuedByOrSuperior : ActId → SubjectId → Prop
  parentLawCeased : VersionId → Prop

def IssuableByCanon34p1 (c : InstructionCase) : Prop :=
  c.executivePower c.issuer ∧
  c.withinCompetence c.issuer c.instruction.id ∧
  (c.explains c.instruction.id c.law ∨
    c.determinesMethod c.instruction.id c.law)

def ObligedByCanon34p1 (c : InstructionCase)
    (executor : SubjectId) : Prop :=
  IssuableByCanon34p1 c ∧ c.dutyToExecuteLaw executor c.law

def OrdinanceEligibleByCanon34p2 (c : InstructionCase)
    (clause : String) : Prop :=
  c.ordinance c.instruction.id clause ∧
  ¬ c.irreconcilableWithLaw c.instruction.id c.law clause

inductive CeasedByCanon34p3 (c : InstructionCase) : Prop where
  | explicit (act : ActId) : c.revocationAct = some act →
      c.issuedByOrSuperior act c.issuer →
      c.explicitlyRevokes act c.instruction.id → CeasedByCanon34p3 c
  | implicit (act : ActId) : c.revocationAct = some act →
      c.issuedByOrSuperior act c.issuer →
      c.implicitlyRevokes act c.instruction.id → CeasedByCanon34p3 c
  | lawCeased : c.parentLawCeased c.law → CeasedByCanon34p3 c

theorem parent_law_cessation_ends_instruction_without_revocation
    (c : InstructionCase)
    (_noRevocation : c.revocationAct = none)
    (ceased : c.parentLawCeased c.law) : CeasedByCanon34p3 c :=
  .lawCeased ceased

theorem instruction_has_no_canon34p3_cessation_without_revocation_or_parent_law_end
    (c : InstructionCase)
    (noRevocation : c.revocationAct = none)
    (lawOperative : ¬ c.parentLawCeased c.law) :
    ¬ CeasedByCanon34p3 c := by
  intro cessation
  cases cessation with
  | explicit act selected _ _ => rw [noRevocation] at selected; cases selected
  | implicit act selected _ _ => rw [noRevocation] at selected; cases selected
  | lawCeased ceased => exact lawOperative ceased

theorem instruction_does_not_bind_nonexecutor
    (c : InstructionCase) (person : SubjectId)
    (noDuty : ¬ c.dutyToExecuteLaw person c.law) :
    ¬ ObligedByCanon34p1 c person :=
  fun obligation => noDuty obligation.2

theorem unreconcilable_instruction_clause_has_no_force
    (c : InstructionCase) (clause : String)
    (conflict : c.irreconcilableWithLaw c.instruction.id c.law clause) :
    ¬ OrdinanceEligibleByCanon34p2 c clause :=
  fun force => force.2 conflict

end CanonLaw.Stage4.GeneralDecreesAndInstructions
