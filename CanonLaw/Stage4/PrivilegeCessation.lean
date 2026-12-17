import CanonLaw.Stage4.AdministrativeActs

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.80, 82–83. The model concerns an identified privilege and distinct routes
of cessation. Prescription and authority judgments are supplied premises,
not inferred from non-use or from a party's assertion. -/
namespace CanonLaw.Stage4.PrivilegeCessation

open CanonLaw.Ontology

inductive PrivilegeBeneficiary where
  | individual (person : PhysicalPersonId)
  | juridic (person : JuridicPersonId)
  | dignityOfPlace (place : TerritoryId)
  | dignityOfThing (thing : String)

structure PrivilegeCase where
  act : CanonLaw.Stage4.AdministrativeActs.SingularAct
  privilegeFact : ActId → Prop
  establishedPrivilege : privilegeFact act.identity
  beneficiary : PrivilegeBeneficiary
  physicalBeneficiaryCoherent : ∀ p, beneficiary = .individual p →
    act.beneficiary = .physical p
  juridicBeneficiaryCoherent : ∀ p, beneficiary = .juridic p →
    act.beneficiary = .juridic p
  grantedOnlyToIndividual : Prop
  grantedToJuridic : Prop
  grantedForDignity : Prop
  individualGrantCoherent : ∀ p, beneficiary = .individual p →
    grantedOnlyToIndividual
  juridicGrantCoherent : ∀ p, beneficiary = .juridic p →
    grantedToJuridic
  dignityGrantCoherent :
    (∃ place, beneficiary = .dignityOfPlace place) ∨
    (∃ thing, beneficiary = .dignityOfThing thing) → grantedForDignity
  harmsChurchOrOthers : Prop
  renunciationAct : ActId
  renouncer : SubjectId
  renunciationOf : ActId → ActId → Prop
  renunciationActor : ActId → SubjectId → Prop
  authorityAccepted : ActId → Prop

def ActualRenunciation (c : PrivilegeCase) : Prop :=
  c.renunciationOf c.renunciationAct c.act.identity ∧
  c.renunciationActor c.renunciationAct c.renouncer

def MayRenounceUnderCanon80 (c : PrivilegeCase) : Prop :=
  match c.beneficiary with
  | .individual p => c.renouncer = .physical p ∧ c.grantedOnlyToIndividual
  | .juridic p => c.renouncer = .juridic p ∧
      ¬ c.harmsChurchOrOthers
  | .dignityOfPlace _ => False
  | .dignityOfThing _ => False

/-- A purported renunciation lacks the c.80 cessation route until competent
acceptance. Authorization to renounce is separate from acceptance. -/
def CeasedByCanon80Renunciation (c : PrivilegeCase) : Prop :=
  ActualRenunciation c ∧ MayRenounceUnderCanon80 c ∧
  c.authorityAccepted c.renunciationAct

theorem unaccepted_renunciation_does_not_end_privilege (c : PrivilegeCase)
    (unaccepted : ¬ c.authorityAccepted c.renunciationAct) :
    ¬ CeasedByCanon80Renunciation c := by
  intro cessation
  exact unaccepted cessation.2.2

theorem individual_may_renounce_individual_grant (c : PrivilegeCase)
    (p : PhysicalPersonId) (individual : c.beneficiary = .individual p)
    (actor : c.renouncer = .physical p) :
    MayRenounceUnderCanon80 c := by
  unfold MayRenounceUnderCanon80
  rw [individual]
  exact ⟨actor, c.individualGrantCoherent p individual⟩

theorem individual_cannot_renounce_juridic_grant (c : PrivilegeCase)
    (p : JuridicPersonId) (individual : PhysicalPersonId)
    (beneficiary : c.beneficiary = .juridic p)
    (actor : c.renouncer = .physical individual) :
    ¬ MayRenounceUnderCanon80 c := by
  unfold MayRenounceUnderCanon80
  rw [beneficiary]
  intro permitted
  rw [actor] at permitted
  cases permitted.1

theorem harmful_juridic_renunciation_is_not_permitted (c : PrivilegeCase)
    (p : JuridicPersonId) (beneficiary : c.beneficiary = .juridic p)
    (harm : c.harmsChurchOrOthers) :
    ¬ MayRenounceUnderCanon80 c := by
  unfold MayRenounceUnderCanon80
  rw [beneficiary]
  intro permitted
  exact permitted.2 harm

/-- C.82 separates use history from prescription. In particular non-use
does not itself establish the external legal fact of prescription. -/
structure PrivilegeUseCase where
  privilege : PrivilegeCase
  burdensOthers : Prop
  nonUse : Prop
  contraryUse : Prop
  legitimatePrescription : Prop

def CeasedByCanon82Use (c : PrivilegeUseCase) : Prop :=
  c.burdensOthers ∧ c.legitimatePrescription

theorem unburdensome_privilege_survives_nonuse (c : PrivilegeUseCase)
    (unburdensome : ¬ c.burdensOthers) :
    ¬ CeasedByCanon82Use c := by
  intro ceased
  exact unburdensome ceased.1

theorem burdensome_privilege_lost_by_prescription (c : PrivilegeUseCase)
    (burdensome : c.burdensOthers)
    (prescribed : c.legitimatePrescription) :
    CeasedByCanon82Use c := ⟨burdensome, prescribed⟩

theorem contrary_use_without_prescription_does_not_end_privilege
    (c : PrivilegeUseCase) (_contrary : c.contraryUse)
    (notPrescribed : ¬ c.legitimatePrescription) :
    ¬ CeasedByCanon82Use c := by
  intro ceased
  exact notPrescribed ceased.2

/-- C.83 §1 preserves the c.142 §2 exception as an explicit relation to the
identified privilege. No general delegated-power calculus is assumed. -/
structure PrivilegeTermCase where
  privilege : PrivilegeCase
  elapsedTerm : Prop
  casesUsed : Nat
  caseLimit : Option Nat
  canon142p2Protects : ActId → Prop

def TermOrCaseExhausted (c : PrivilegeTermCase) : Prop :=
  c.elapsedTerm ∨ ∃ limit, c.caseLimit = some limit ∧ limit ≤ c.casesUsed

def CeasedByCanon83p1 (c : PrivilegeTermCase) : Prop :=
  TermOrCaseExhausted c ∧ ¬ c.canon142p2Protects c.privilege.act.identity

theorem term_expiry_ends_unprotected_privilege (c : PrivilegeTermCase)
    (elapsed : c.elapsedTerm)
    (noException : ¬ c.canon142p2Protects c.privilege.act.identity) :
    CeasedByCanon83p1 c := ⟨Or.inl elapsed, noException⟩

theorem exact_case_limit_ends_unprotected_privilege (c : PrivilegeTermCase)
    (limit : Nat) (specified : c.caseLimit = some limit)
    (used : limit ≤ c.casesUsed)
    (noException : ¬ c.canon142p2Protects c.privilege.act.identity) :
    CeasedByCanon83p1 c :=
  ⟨Or.inr ⟨limit, specified, used⟩, noException⟩

theorem canon142p2_exception_blocks_this_expiry_route
    (c : PrivilegeTermCase)
    (exception : c.canon142p2Protects c.privilege.act.identity) :
    ¬ CeasedByCanon83p1 c := by
  intro ceased
  exact ceased.2 exception

/-- C.83 §2 requires a judgment by competent authority about a change in
circumstances. Actual change without that judgment does not trigger this
route. The harmful and illicit outcomes remain alternatives. -/
structure ChangedCircumstancesCase where
  privilege : PrivilegeCase
  authority : SubjectId
  competent : SubjectId → ActId → Prop
  changed : Prop
  judgedHarmful : SubjectId → ActId → Prop
  judgedIllicitUse : SubjectId → ActId → Prop

def CeasedByCanon83p2 (c : ChangedCircumstancesCase) : Prop :=
  c.changed ∧ c.competent c.authority c.privilege.act.identity ∧
  (c.judgedHarmful c.authority c.privilege.act.identity ∨
    c.judgedIllicitUse c.authority c.privilege.act.identity)

theorem change_without_competent_judgment_does_not_end_privilege
    (c : ChangedCircumstancesCase)
    (noCompetence : ¬ c.competent c.authority c.privilege.act.identity) :
    ¬ CeasedByCanon83p2 c := by
  intro ceased
  exact noCompetence ceased.2.1

theorem harmful_competent_judgment_ends_privilege
    (c : ChangedCircumstancesCase) (changed : c.changed)
    (competent : c.competent c.authority c.privilege.act.identity)
    (harmful : c.judgedHarmful c.authority c.privilege.act.identity) :
    CeasedByCanon83p2 c := ⟨changed, competent, Or.inl harmful⟩

/-- C.84 distinguishes deserving deprivation from an ordinary's duty after
an unsuccessful warning. The warning is attached to the same privilege and
precedes the subsequent grave abuse. -/
structure PrivilegeAbuseCase where
  privilege : PrivilegeCase
  facts : CoherentFacts
  holder : SubjectId
  holderOf : ActId → SubjectId → Prop
  actualHolder : holderOf privilege.act.identity holder
  ordinary : SubjectId
  apostolicSee : SubjectId
  distinctAuthorities : ordinary ≠ apostolicSee
  isOrdinaryFor : SubjectId → SubjectId → Prop
  competentOrdinary : isOrdinaryFor ordinary holder
  warning : Event
  warningOccurred : eventCoherent facts warning
  warningOf : EventId → ActId → SubjectId → Prop
  warningRelevant : warningOf warning.id privilege.act.identity holder
  abuse : Event
  abuseOccurred : eventCoherent facts abuse
  abuseOf : EventId → ActId → SubjectId → Prop
  abuseRelevant : abuseOf abuse.id privilege.act.identity holder
  warningBeforeAbuse : warning.occurredAt.tick < abuse.occurredAt.tick
  warningInVain : EventId → EventId → Prop
  unsuccessful : warningInVain warning.id abuse.id
  abuseGrave : EventId → Prop

def PrivilegeAbuseCase.grantorWasOrdinary (c : PrivilegeAbuseCase) : Prop :=
  c.privilege.act.issuer = c.ordinary

def PrivilegeAbuseCase.grantedByApostolicSee (c : PrivilegeAbuseCase) : Prop :=
  c.privilege.act.issuer = c.apostolicSee

def DeservesDeprivationByCanon84 (c : PrivilegeAbuseCase) : Prop :=
  eventCoherent c.facts c.abuse

def DutyToDepriveByCanon84 (c : PrivilegeAbuseCase) : Prop :=
  eventCoherent c.facts c.abuse ∧ c.abuseGrave c.abuse.id ∧
  c.warningInVain c.warning.id c.abuse.id ∧ c.grantorWasOrdinary

def DutyToNotifyApostolicSeeByCanon84 (c : PrivilegeAbuseCase) : Prop :=
  eventCoherent c.facts c.abuse ∧ c.grantedByApostolicSee

theorem warned_grave_abuse_of_own_grant_requires_deprivation
    (c : PrivilegeAbuseCase)
    (grave : c.abuseGrave c.abuse.id)
    (ownGrant : c.grantorWasOrdinary) :
    DutyToDepriveByCanon84 c :=
  ⟨c.abuseOccurred, grave, c.unsuccessful, ownGrant⟩

theorem apostolic_grant_requires_notification_not_own_grant_route
    (c : PrivilegeAbuseCase)
    (apostolic : c.grantedByApostolicSee) :
    DutyToNotifyApostolicSeeByCanon84 c ∧
      ¬ DutyToDepriveByCanon84 c := by
  refine ⟨⟨c.abuseOccurred, apostolic⟩, ?_⟩
  intro deprivation
  exact c.distinctAuthorities (deprivation.2.2.2.symm.trans apostolic)

theorem nongrave_abuse_can_deserve_but_not_trigger_canon84_deprivation
    (c : PrivilegeAbuseCase)
    (notGrave : ¬ c.abuseGrave c.abuse.id) :
    DeservesDeprivationByCanon84 c ∧ ¬ DutyToDepriveByCanon84 c := by
  refine ⟨c.abuseOccurred, ?_⟩
  intro duty
  exact notGrave duty.2.1

end CanonLaw.Stage4.PrivilegeCessation
