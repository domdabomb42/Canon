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
  soleGrantExcludesOtherKinds : grantedOnlyToIndividual →
    ¬ grantedToJuridic ∧ ¬ grantedForDignity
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
  renouncedAt : Instant
  renunciationOccurredAt : ActId → Instant → Prop
  acceptedBy : ActId → SubjectId → Instant → Prop
  authorityCompetentToAccept : SubjectId → ActId → Instant → Prop

def ActualRenunciation (c : PrivilegeCase) : Prop :=
  c.renunciationOf c.renunciationAct c.act.identity ∧
  c.renunciationActor c.renunciationAct c.renouncer ∧
  c.renunciationOccurredAt c.renunciationAct c.renouncedAt ∧
  c.act.issuedAt.tick ≤ c.renouncedAt.tick

def MayRenounceDignityGrantAsJuridicPerson (c : PrivilegeCase) : Prop :=
  c.grantedToJuridic ∧
    (∃ p, c.act.beneficiary = .juridic p ∧ c.renouncer = .juridic p) ∧
    ¬ c.harmsChurchOrOthers

def MayRenounceUnderCanon80 (c : PrivilegeCase) : Prop :=
  match c.beneficiary with
  | .individual p => c.renouncer = .physical p ∧ c.grantedOnlyToIndividual
  | .juridic p => c.renouncer = .juridic p ∧
      ¬ c.harmsChurchOrOthers
  | .dignityOfPlace _ => MayRenounceDignityGrantAsJuridicPerson c
  | .dignityOfThing _ => MayRenounceDignityGrantAsJuridicPerson c

def CompetentAcceptanceOfRenunciation (c : PrivilegeCase) : Prop :=
  ∃ authority time,
    c.acceptedBy c.renunciationAct authority time ∧
    c.authorityCompetentToAccept authority c.act.identity time ∧
    c.renouncedAt.tick ≤ time.tick

/-- A purported renunciation lacks the c.80 cessation route until competent
acceptance. Authorization to renounce is separate from acceptance. -/
def CeasedByCanon80Renunciation (c : PrivilegeCase) : Prop :=
  ActualRenunciation c ∧ MayRenounceUnderCanon80 c ∧
  CompetentAcceptanceOfRenunciation c

theorem unaccepted_renunciation_does_not_end_privilege (c : PrivilegeCase)
    (unaccepted : ¬ CompetentAcceptanceOfRenunciation c) :
    ¬ CeasedByCanon80Renunciation c := by
  intro cessation
  exact unaccepted cessation.2.2

theorem individual_may_renounce_individual_grant (c : PrivilegeCase)
    (p : PhysicalPersonId) (individual : c.beneficiary = .individual p)
    (actor : c.renouncer = .physical p)
    (soleBenefit : c.grantedOnlyToIndividual) :
    MayRenounceUnderCanon80 c := by
  unfold MayRenounceUnderCanon80
  rw [individual]
  exact ⟨actor, soleBenefit⟩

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

theorem individual_cannot_renounce_dignity_grant
    (c : PrivilegeCase) (p : PhysicalPersonId)
    (individual : c.renouncer = .physical p)
    (dignity : c.grantedForDignity) :
    ¬ MayRenounceUnderCanon80 c := by
  unfold MayRenounceUnderCanon80
  split
  · intro allowed
    exact (c.soleGrantExcludesOtherKinds allowed.2).2 dignity
  · intro allowed
    rw [individual] at allowed
    cases allowed.1
  · intro allowed
    rcases allowed.2.1 with ⟨j, _, renouncer⟩
    rw [individual] at renouncer
    cases renouncer
  · intro allowed
    rcases allowed.2.1 with ⟨j, _, renouncer⟩
    rw [individual] at renouncer
    cases renouncer

theorem dignity_grant_to_juridic_person_requires_no_harm
    (c : PrivilegeCase)
    (harm : c.harmsChurchOrOthers) :
    ¬ MayRenounceDignityGrantAsJuridicPerson c :=
  fun permitted => permitted.2.2 harm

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
  assessedAt : Instant
  termEndsAt : ActId → Instant → Prop
  casesUsed : List ActId
  usedCasesDistinct : casesUsed.Nodup
  completedCaseOf : ActId → ActId → Instant → Prop
  completeCases : ∀ used, used ∈ casesUsed ↔
    completedCaseOf used privilege.act.identity assessedAt
  specifiedCaseLimit : ActId → Nat → Prop
  canon142p2Protects : ActId → Prop

def ElapsedPrivilegeTerm (c : PrivilegeTermCase) : Prop :=
  ∃ endpoint, c.termEndsAt c.privilege.act.identity endpoint ∧
    c.privilege.act.issuedAt.tick ≤ endpoint.tick ∧
    endpoint.tick ≤ c.assessedAt.tick

def TermOrCaseExhausted (c : PrivilegeTermCase) : Prop :=
  ElapsedPrivilegeTerm c ∨ ∃ limit,
    c.specifiedCaseLimit c.privilege.act.identity limit ∧
      limit ≤ c.casesUsed.length

def CeasedByCanon83p1 (c : PrivilegeTermCase) : Prop :=
  TermOrCaseExhausted c ∧ ¬ c.canon142p2Protects c.privilege.act.identity

theorem term_expiry_ends_unprotected_privilege (c : PrivilegeTermCase)
    (elapsed : ElapsedPrivilegeTerm c)
    (noException : ¬ c.canon142p2Protects c.privilege.act.identity) :
    CeasedByCanon83p1 c := ⟨Or.inl elapsed, noException⟩

theorem exact_case_limit_ends_unprotected_privilege (c : PrivilegeTermCase)
    (limit : Nat) (specified : c.specifiedCaseLimit c.privilege.act.identity limit)
    (used : limit ≤ c.casesUsed.length)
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
  facts : CoherentFacts
  changeEvent : EventId
  changedAt : Instant
  changeOccurred : facts.facts.eventOccurred changeEvent changedAt
  changeAfterGrant : privilege.act.issuedAt.tick < changedAt.tick
  changesCircumstancesOf : EventId → ActId → Prop
  authority : SubjectId
  judgment : ActId
  judgedAt : Instant
  judgmentAfterChange : changedAt.tick ≤ judgedAt.tick
  competent : SubjectId → ActId → Instant → Prop
  actualJudgmentBy : ActId → SubjectId → Instant → Prop
  judgedHarmfulBecauseOfChange : ActId → ActId → EventId → Prop
  judgedIllicitUseBecauseOfChange : ActId → ActId → EventId → Prop

def CeasedByCanon83p2 (c : ChangedCircumstancesCase) : Prop :=
  c.changesCircumstancesOf c.changeEvent c.privilege.act.identity ∧
  c.competent c.authority c.privilege.act.identity c.judgedAt ∧
  c.actualJudgmentBy c.judgment c.authority c.judgedAt ∧
  (c.judgedHarmfulBecauseOfChange c.judgment c.privilege.act.identity c.changeEvent ∨
    c.judgedIllicitUseBecauseOfChange c.judgment c.privilege.act.identity c.changeEvent)

theorem change_without_competent_judgment_does_not_end_privilege
    (c : ChangedCircumstancesCase)
    (noCompetence : ¬ c.competent c.authority c.privilege.act.identity c.judgedAt) :
    ¬ CeasedByCanon83p2 c := by
  intro ceased
  exact noCompetence ceased.2.1

theorem harmful_competent_judgment_ends_privilege
    (c : ChangedCircumstancesCase)
    (changed : c.changesCircumstancesOf c.changeEvent c.privilege.act.identity)
    (competent : c.competent c.authority c.privilege.act.identity c.judgedAt)
    (judgment : c.actualJudgmentBy c.judgment c.authority c.judgedAt)
    (harmful : c.judgedHarmfulBecauseOfChange c.judgment c.privilege.act.identity c.changeEvent) :
    CeasedByCanon83p2 c := ⟨changed, competent, judgment, Or.inl harmful⟩

/-- C.84's first sentence concerns actual abuse, without requiring warning
or severity. The subsequent duties are attached to the warned grave case. -/
structure PrivilegeAbuseCase where
  privilege : PrivilegeCase
  facts : CoherentFacts
  holder : SubjectId
  holderOf : ActId → SubjectId → Prop
  actualHolder : holderOf privilege.act.identity holder
  abuse : Event
  abuseOccurred : eventCoherent facts abuse
  abuseOf : EventId → ActId → SubjectId → Prop
  abuseRelevant : abuseOf abuse.id privilege.act.identity holder
  abuseAfterGrant : privilege.act.issuedAt.tick ≤ abuse.occurredAt.tick
  abuseGrave : EventId → Prop

structure WarnedPrivilegeAbuseCase where
  case : PrivilegeAbuseCase
  ordinary : SubjectId
  apostolicSee : SubjectId
  isApostolicSee : SubjectId → Prop
  identifiedSee : isApostolicSee apostolicSee
  distinctAuthorities : ordinary ≠ apostolicSee
  isOrdinaryFor : SubjectId → SubjectId → Instant → Prop
  competentOrdinary : isOrdinaryFor ordinary case.holder case.abuse.occurredAt
  warning : Event
  warningOccurred : eventCoherent case.facts warning
  warningOf : EventId → ActId → SubjectId → Prop
  warningRelevant : warningOf warning.id case.privilege.act.identity case.holder
  warningAfterGrant : case.privilege.act.issuedAt.tick ≤ warning.occurredAt.tick
  warningBeforeAbuse : warning.occurredAt.tick < case.abuse.occurredAt.tick
  warningInVain : EventId → EventId → Prop
  unsuccessful : warningInVain warning.id case.abuse.id

def WarnedPrivilegeAbuseCase.grantorWasOrdinary (c : WarnedPrivilegeAbuseCase) : Prop :=
  c.case.privilege.act.issuer = c.ordinary

def WarnedPrivilegeAbuseCase.grantedByApostolicSee (c : WarnedPrivilegeAbuseCase) : Prop :=
  c.case.privilege.act.issuer = c.apostolicSee

def DeservesDeprivationByCanon84 (c : PrivilegeAbuseCase) : Prop :=
  eventCoherent c.facts c.abuse ∧ c.abuseOf c.abuse.id c.privilege.act.identity c.holder

def WarnedGraveAbuseByCanon84 (c : WarnedPrivilegeAbuseCase) : Prop :=
  DeservesDeprivationByCanon84 c.case ∧ c.case.abuseGrave c.case.abuse.id ∧
  c.warningInVain c.warning.id c.case.abuse.id

def DutyToDepriveByCanon84 (c : WarnedPrivilegeAbuseCase) : Prop :=
  WarnedGraveAbuseByCanon84 c ∧ c.grantorWasOrdinary

/-- At least the warned grave-abuse case requires notification in place of
an ordinary's own-grant deprivation route for an Apostolic See grant. -/
def DutyToNotifyApostolicSeeByCanon84 (c : WarnedPrivilegeAbuseCase) : Prop :=
  WarnedGraveAbuseByCanon84 c ∧ c.grantedByApostolicSee

theorem warned_grave_abuse_of_own_grant_requires_deprivation
    (c : WarnedPrivilegeAbuseCase)
    (grave : c.case.abuseGrave c.case.abuse.id)
    (ownGrant : c.grantorWasOrdinary) :
    DutyToDepriveByCanon84 c :=
  ⟨⟨⟨c.case.abuseOccurred, c.case.abuseRelevant⟩, grave, c.unsuccessful⟩, ownGrant⟩

theorem apostolic_grant_requires_notification_not_own_grant_route
    (c : WarnedPrivilegeAbuseCase)
    (grave : c.case.abuseGrave c.case.abuse.id)
    (apostolic : c.grantedByApostolicSee) :
    DutyToNotifyApostolicSeeByCanon84 c ∧
      ¬ DutyToDepriveByCanon84 c := by
  refine ⟨⟨⟨⟨c.case.abuseOccurred, c.case.abuseRelevant⟩, grave, c.unsuccessful⟩, apostolic⟩, ?_⟩
  intro deprivation
  exact c.distinctAuthorities (deprivation.2.symm.trans apostolic)

theorem nongrave_abuse_can_deserve_but_not_trigger_canon84_deprivation
    (c : WarnedPrivilegeAbuseCase)
    (notGrave : ¬ c.case.abuseGrave c.case.abuse.id) :
    DeservesDeprivationByCanon84 c.case ∧ ¬ DutyToDepriveByCanon84 c := by
  refine ⟨⟨c.case.abuseOccurred, c.case.abuseRelevant⟩, ?_⟩
  intro duty
  exact notGrave duty.1.2.1

end CanonLaw.Stage4.PrivilegeCessation
