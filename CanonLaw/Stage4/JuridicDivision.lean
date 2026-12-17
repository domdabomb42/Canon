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
  dividedAt : Instant
  divisionOccurred : facts.eventOccurred divisionEvent dividedAt
  source : Entity
  sourcePublic : source.publicity = .publicEntity
  divisionForm : DivisionForm
  beneficiaries : List JuridicPersonId
  atLeastTwo : 2 ≤ beneficiaries.length
  distinctBeneficiaries : beneficiaries.Nodup
  sourceIncluded : source.identity ∈ beneficiaries
  separatedRecipient : JuridicPersonId
  recipientIncluded : separatedRecipient ∈ beneficiaries
  formCoherent : divisionForm = .unitedToExisting separatedRecipient ∨
    divisionForm = .erectedPublic separatedRecipient
  dividesAggregate : EventId → JuridicPersonId → JuridicPersonId → Prop
  actualDivision : dividesAggregate divisionEvent source.identity
    separatedRecipient
  competentAuthority : SubjectId
  authorizedToDivide : SubjectId → JuridicPersonId → Prop
  authorized : authorizedToDivide competentAuthority source.identity
  executor : Option SubjectId
  executionBy : SubjectId
  executionAuthorized : executionBy = competentAuthority ∨
    executor = some executionBy
  patrimony : PatrimonyModel
  founderDonorIntentObserved : PatrimonialItem → Prop
  acquiredRightsObserved : PatrimonialItem → Prop
  approvedStatutesObserved : Prop
  circumstancesAndNeedsConsidered : JuridicPersonId → Prop
  commonDivisible : List PatrimonialItem
  commonIndivisible : List PatrimonialItem
  disjointKinds : ∀ item, item ∈ commonDivisible →
    item ∉ commonIndivisible
  totalAmount : PatrimonialItem → Nat
  allocatedAmount : PatrimonialItem → JuridicPersonId → Nat
  dueProportionInEquityAndJustice : PatrimonialItem →
    JuridicPersonId → Nat → Prop
  useRight : PatrimonialItem → JuridicPersonId → Prop
  usufructRight : PatrimonialItem → JuridicPersonId → Prop
  properObligation : PatrimonialItem → JuridicPersonId → Prop

def DivisionPrerequisitesByCanon122 (c : DivisionCase) : Prop :=
  c.authorizedToDivide c.competentAuthority c.source.identity ∧
  c.approvedStatutesObserved ∧
  (∀ item, item ∈ c.commonDivisible ∨ item ∈ c.commonIndivisible →
    c.founderDonorIntentObserved item ∧ c.acquiredRightsObserved item) ∧
  (∀ p, p ∈ c.beneficiaries → c.circumstancesAndNeedsConsidered p)

def DivisibleAllocationByCanon122n1 (c : DivisionCase) : Prop :=
  ∀ item, item ∈ c.commonDivisible →
    (c.beneficiaries.map (c.allocatedAmount item)).sum =
      c.totalAmount item ∧
    ∀ p, p ∈ c.beneficiaries →
      c.dueProportionInEquityAndJustice item p
        (c.allocatedAmount item p)

def IndivisibleAllocationByCanon122n2 (c : DivisionCase) : Prop :=
  ∀ item, item ∈ c.commonIndivisible →
    ∀ p, p ∈ c.beneficiaries →
      c.useRight item p ∧ c.usufructRight item p ∧
      c.properObligation item p ∧
      c.dueProportionInEquityAndJustice item p
        (c.allocatedAmount item p)

def LawfulDivisionByCanon122 (c : DivisionCase) : Prop :=
  DivisionPrerequisitesByCanon122 c ∧
  DivisibleAllocationByCanon122n1 c ∧
  IndivisibleAllocationByCanon122n2 c

theorem unapproved_statutes_block_lawful_division
    (c : DivisionCase) (notObserved : ¬ c.approvedStatutesObserved) :
    ¬ LawfulDivisionByCanon122 c := by
  intro lawful
  exact notObserved lawful.1.2.1

theorem omitted_needs_block_lawful_division
    (c : DivisionCase) (p : JuridicPersonId)
    (beneficiary : p ∈ c.beneficiaries)
    (omitted : ¬ c.circumstancesAndNeedsConsidered p) :
    ¬ LawfulDivisionByCanon122 c := by
  intro lawful
  exact omitted (lawful.1.2.2.2 p beneficiary)

theorem divisible_allocations_conserve_identified_total
    (c : DivisionCase) (lawful : LawfulDivisionByCanon122 c)
    (item : PatrimonialItem) (divisible : item ∈ c.commonDivisible) :
    (c.beneficiaries.map (c.allocatedAmount item)).sum =
      c.totalAmount item :=
  (lawful.2.1 item divisible).1

theorem indivisible_good_grants_each_use_and_usufruct
    (c : DivisionCase) (lawful : LawfulDivisionByCanon122 c)
    (item : PatrimonialItem) (common : item ∈ c.commonIndivisible)
    (p : JuridicPersonId) (beneficiary : p ∈ c.beneficiaries) :
    c.useRight item p ∧ c.usufructRight item p := by
  exact ⟨(lawful.2.2 item common p beneficiary).1,
    (lawful.2.2 item common p beneficiary).2.1⟩

theorem no_indivisible_item_is_divided_as_divisible
    (c : DivisionCase) (item : PatrimonialItem)
    (divisible : item ∈ c.commonDivisible) :
    item ∉ c.commonIndivisible :=
  c.disjointKinds item divisible

end CanonLaw.Stage4.JuridicDivision
