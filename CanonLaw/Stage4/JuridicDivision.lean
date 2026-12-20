import CanonLaw.Stage4.JuridicPatrimony

/-! C.122 and nn.1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Numerical allocation
is kept separate from the contextual judgment of due proportion in equity and
justice. -/
namespace CanonLaw.Stage4.JuridicDivision

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons
open CanonLaw.Stage4.JuridicPatrimony

inductive DivisionForm where
  | unitedToExisting (recipient : JuridicPersonId)
  | erectedPublic (recipient : JuridicPersonId)
  deriving DecidableEq

structure DivisionCase where
  facts : FactualModel
  divisionEvent : EventId
  before : Instant
  dividedAt : Instant
  chronological : before.tick < dividedAt.tick
  divisionOccurred : facts.eventOccurred divisionEvent dividedAt
  source : Entity
  sourcePublic : source.publicity = .publicEntity
  juridicPersonalityAt : JuridicPersonId → Instant → Prop
  recognizedPublicAt : JuridicPersonId → Instant → Prop
  sourcePersonality : juridicPersonalityAt source.identity before
  sourceRecognizedPublic : recognizedPublicAt source.identity before
  sourceContinues : juridicPersonalityAt source.identity dividedAt
  divisionForm : DivisionForm
  beneficiaries : List JuridicPersonId
  atLeastTwo : 2 ≤ beneficiaries.length
  distinctBeneficiaries : beneficiaries.Nodup
  sourceIncluded : source.identity ∈ beneficiaries
  separatedRecipient : JuridicPersonId
  recipientIncluded : separatedRecipient ∈ beneficiaries
  recipientDistinct : separatedRecipient ≠ source.identity
  onlyAffectedEntities : ∀ p ∈ beneficiaries, p = source.identity ∨ p = separatedRecipient
  recipientQualified : match divisionForm with
    | .unitedToExisting recipient => juridicPersonalityAt recipient before ∧ juridicPersonalityAt recipient dividedAt
    | .erectedPublic recipient => ¬ juridicPersonalityAt recipient before ∧
        juridicPersonalityAt recipient dividedAt ∧ recognizedPublicAt recipient dividedAt
  formCoherent : divisionForm = .unitedToExisting separatedRecipient ∨
    divisionForm = .erectedPublic separatedRecipient
  dividesAggregate : EventId → JuridicPersonId → JuridicPersonId → Prop
  actualDivision : dividesAggregate divisionEvent source.identity
    separatedRecipient
  competentAuthority : SubjectId
  authorizedToDivide : SubjectId → JuridicPersonId → Instant → Prop
  authorized : authorizedToDivide competentAuthority source.identity dividedAt
  executorAuthorizedBy : SubjectId → SubjectId → EventId → Prop
  executedBy : SubjectId → EventId → Prop
  patrimony : PatrimonyModel
  affectedPatrimonialItem : PatrimonialItem → Prop
  approvedStatutesObserved : JuridicPersonId → EventId → Prop
  circumstancesAndNeedsConsidered : JuridicPersonId → Prop
  commonDivisible : List PatrimonialItem
  commonDivisibleSurveyComplete : Prop
  commonDivisibleAt : PatrimonialItem → EventId → Prop
  divisibleRosterCoherent : ∀ item, item ∈ commonDivisible ↔ commonDivisibleAt item divisionEvent
  divisibleAffected : ∀ item ∈ commonDivisible, affectedPatrimonialItem item
  commonIndivisible : List PatrimonialItem
  commonIndivisibleSurveyComplete : Prop
  commonIndivisibleAt : PatrimonialItem → EventId → Prop
  indivisibleRosterCoherent : ∀ item, item ∈ commonIndivisible ↔ commonIndivisibleAt item divisionEvent
  indivisibleGood : ∀ item ∈ commonIndivisible, ∃ id, item = .good id
  indivisibleAffected : ∀ item ∈ commonIndivisible, affectedPatrimonialItem item
  disjointKinds : ∀ item, item ∈ commonDivisible →
    item ∉ commonIndivisible
  totalAmount : PatrimonialItem → Nat
  actualTotalAmount : PatrimonialItem → JuridicPersonId → Instant → Nat → Prop
  allocatedAmount : PatrimonialItem → JuridicPersonId → Nat
  allocationOccurred : PatrimonialItem → JuridicPersonId → EventId → Nat → Prop
  dueProportionInEquityAndJustice : PatrimonialItem →
    JuridicPersonId → Nat → Prop
  useRight : PatrimonialItem → JuridicPersonId → EventId → Prop
  usufructRight : PatrimonialItem → JuridicPersonId → EventId → Prop
  dueUseAndUsufructProportion : PatrimonialItem → JuridicPersonId → EventId → Prop
  burdensSurveyComplete : PatrimonialItem → Prop
  burdenProperTo : ObligationId → PatrimonialItem → Prop
  properBurdenAffected : ∀ item ∈ commonIndivisible, ∀ burden,
    burdenProperTo burden item → affectedPatrimonialItem (.obligation burden)
  properObligation : ObligationId → JuridicPersonId → EventId → Prop
  dueBurdenProportion : ObligationId → JuridicPersonId → EventId → Prop

def DivisionDutyByCanon122 (c : DivisionCase) : Prop :=
  c.authorizedToDivide c.competentAuthority c.source.identity c.dividedAt

def AuthorizedDivisionExecutionByCanon122 (c : DivisionCase) : Prop :=
  ∃ executor, c.executedBy executor c.divisionEvent ∧
    (executor = c.competentAuthority ∨
      c.executorAuthorizedBy c.competentAuthority executor c.divisionEvent)

def DivisionPrerequisitesByCanon122 (c : DivisionCase) : Prop :=
  DivisionDutyByCanon122 c ∧
  c.approvedStatutesObserved c.source.identity c.divisionEvent ∧
  (∀ item, c.affectedPatrimonialItem item →
    ∀ p ∈ c.beneficiaries,
      PreservesPatrimonialRestrictions c.patrimony item c.source.identity (.juridic p) c.dividedAt) ∧
  (∀ p, p ∈ c.beneficiaries → c.circumstancesAndNeedsConsidered p) ∧
  AuthorizedDivisionExecutionByCanon122 c

def DivisibleAllocationByCanon122n1 (c : DivisionCase) : Prop :=
  c.commonDivisibleSurveyComplete ∧
  ∀ item, item ∈ c.commonDivisible →
    c.patrimony.belongsTo item c.source.identity c.before ∧
    c.actualTotalAmount item c.source.identity c.before (c.totalAmount item) ∧
    (c.beneficiaries.map (c.allocatedAmount item)).sum = c.totalAmount item ∧
    ∀ p, p ∈ c.beneficiaries →
      c.allocationOccurred item p c.divisionEvent (c.allocatedAmount item p) ∧
      c.circumstancesAndNeedsConsidered p ∧
      c.dueProportionInEquityAndJustice item p (c.allocatedAmount item p)

def IndivisibleAllocationByCanon122n2 (c : DivisionCase) : Prop :=
  c.commonIndivisibleSurveyComplete ∧
  ∀ item, item ∈ c.commonIndivisible →
    c.patrimony.belongsTo item c.source.identity c.before ∧
    c.burdensSurveyComplete item ∧
    ∀ p, p ∈ c.beneficiaries →
      c.useRight item p c.divisionEvent ∧ c.usufructRight item p c.divisionEvent ∧
      c.dueUseAndUsufructProportion item p c.divisionEvent ∧
      (∀ burden, c.burdenProperTo burden item →
        c.properObligation burden p c.divisionEvent ∧
        c.dueBurdenProportion burden p c.divisionEvent)

def LawfulDivisionByCanon122 (c : DivisionCase) : Prop :=
  DivisionPrerequisitesByCanon122 c ∧
  DivisibleAllocationByCanon122n1 c ∧
  IndivisibleAllocationByCanon122n2 c

theorem unapproved_statutes_block_lawful_division
    (c : DivisionCase) (notObserved : ¬ c.approvedStatutesObserved c.source.identity c.divisionEvent) :
    ¬ LawfulDivisionByCanon122 c := by
  intro lawful
  exact notObserved lawful.1.2.1

theorem omitted_needs_block_lawful_division
    (c : DivisionCase) (p : JuridicPersonId)
    (beneficiary : p ∈ c.beneficiaries)
    (omitted : ¬ c.circumstancesAndNeedsConsidered p) :
    ¬ LawfulDivisionByCanon122 c := by
  intro lawful
  exact omitted (lawful.1.2.2.2.1 p beneficiary)

theorem divisible_allocations_conserve_identified_total
    (c : DivisionCase) (lawful : LawfulDivisionByCanon122 c)
    (item : PatrimonialItem) (divisible : item ∈ c.commonDivisible) :
    (c.beneficiaries.map (c.allocatedAmount item)).sum =
      c.totalAmount item :=
  (lawful.2.1.2 item divisible).2.2.1

theorem indivisible_good_grants_each_use_and_usufruct
    (c : DivisionCase) (lawful : LawfulDivisionByCanon122 c)
    (item : PatrimonialItem) (common : item ∈ c.commonIndivisible)
    (p : JuridicPersonId) (beneficiary : p ∈ c.beneficiaries) :
    c.useRight item p c.divisionEvent ∧ c.usufructRight item p c.divisionEvent := by
  exact ⟨(lawful.2.2.2 item common).2.2 p beneficiary |>.1,
    (lawful.2.2.2 item common).2.2 p beneficiary |>.2.1⟩

theorem no_indivisible_item_is_divided_as_divisible
    (c : DivisionCase) (item : PatrimonialItem)
    (divisible : item ∈ c.commonDivisible) :
    item ∉ c.commonIndivisible :=
  c.disjointKinds item divisible

end CanonLaw.Stage4.JuridicDivision
