import CanonLaw.Stage4.BaptismalAscription

/-! C.112 §§1–3, local Latin witness, also registered in the 2016
instrument. Ground for transfer, exercise of return permission,
effect time, and register duty are distinct. Authority, validity of
baptism and marriages, and prior transfer effects are supplied facts. -/
namespace CanonLaw.Stage4.ChurchAscriptionTransfer

open CanonLaw.Ontology
open CanonLaw.Stage4.AscriptionPrescription

structure ChurchTransferCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  currentChurch : ChurchId
  targetChurch : ChurchId
  latinChurch : ChurchId
  differentChurch : currentChurch ≠ targetChurch
  isSuiIuris : ChurchId → Prop
  targetSuiIuris : isSuiIuris targetChurch
  baptism : EventId
  baptizedAt : Instant
  baptismOccurred : facts.facts.eventOccurred baptism baptizedAt
  baptismOf : EventId → PhysicalPersonId → Prop
  actualBaptism : baptismOf baptism person
  groundAt : Instant
  afterBaptism : baptizedAt.tick ≤ groundAt.tick
  ascribedAt : PhysicalPersonId → ChurchId → Instant → Prop
  currentAscription : ascribedAt person currentChurch groundAt
  apostolicSee : SubjectId
  recognizedApostolicSee : SubjectId → Prop
  seeRecognized : recognizedApostolicSee apostolicSee
  apostolicPermission : Option ActId
  permissionFor : ActId → PhysicalPersonId → ChurchId → Prop
  permissionFromSee : ActId → SubjectId → Prop
  obtainedPermissionBy : ActId → PhysicalPersonId → Instant → Prop
  marriageDeclaration : Option (ActId × Instant)
  marriageOf : EventId → PhysicalPersonId → PhysicalPersonId → Prop
  marriageConcludedOrOngoingAt : EventId → Instant → Prop
  declarationBySpouse : ActId → PhysicalPersonId → ChurchId → Prop
  marriageEndedAt : EventId → Option Instant
  parentOf : PhysicalPersonId → PhysicalPersonId → Prop
  parentLegitimatelyTransferred : PhysicalPersonId → ChurchId → Instant → Prop
  parentTransferUnder112n1Or2 : PhysicalPersonId → ChurchId → Instant → Prop
  mixedMarriage : EventId → Prop
  catholicParty : PhysicalPersonId → Prop
  previousTransferEffect : PhysicalPersonId → ChurchId → ChurchId → Instant → Prop
  sacramentalPracticeIn : PhysicalPersonId → ChurchId → Instant → Prop

def ApostolicPermissionRoute (c : ChurchTransferCase) : Prop :=
  ∃ act, c.apostolicPermission = some act ∧
    c.permissionFor act c.person c.targetChurch ∧
    c.permissionFromSee act c.apostolicSee ∧
    c.obtainedPermissionBy act c.person c.groundAt

def SpouseDeclarationRoute (c : ChurchTransferCase) (spouse : PhysicalPersonId)
    (marriage : EventId) (act : ActId) (time : Instant) : Prop :=
  spouse ≠ c.person ∧
  c.marriageOf marriage c.person spouse ∧
  c.marriageConcludedOrOngoingAt marriage time ∧
  c.ascribedAt spouse c.targetChurch time ∧
  c.marriageDeclaration = some (act, time) ∧
  c.declarationBySpouse act c.person c.targetChurch ∧
  time = c.groundAt

def UnderFourteenAtGround (c : ChurchTransferCase) : Prop :=
  ∃ age, c.facts.ageAt c.person c.groundAt = some age ∧ age.completedYears < 14

def TransferredParentChildRoute (c : ChurchTransferCase) : Prop :=
  UnderFourteenAtGround c ∧ ∃ parent,
    c.parentOf parent c.person ∧
    c.parentTransferUnder112n1Or2 parent c.targetChurch c.groundAt

def MixedMarriageChildRoute (c : ChurchTransferCase) : Prop :=
  UnderFourteenAtGround c ∧ ∃ parent spouse marriage,
    c.parentOf parent c.person ∧ parent ≠ spouse ∧
    c.marriageOf marriage parent spouse ∧ c.mixedMarriage marriage ∧
    c.marriageConcludedOrOngoingAt marriage c.groundAt ∧ c.catholicParty parent ∧
    c.parentLegitimatelyTransferred parent c.targetChurch c.groundAt

inductive TransferByCanon112p1 (c : ChurchTransferCase) : Prop where
  | apostolicPermission : ApostolicPermissionRoute c → TransferByCanon112p1 c
  | spouseDeclaration (spouse : PhysicalPersonId) (marriage : EventId)
      (act : ActId) (time : Instant) :
      SpouseDeclarationRoute c spouse marriage act time → TransferByCanon112p1 c
  | childOfTransferredParent : TransferredParentChildRoute c → TransferByCanon112p1 c
  | mixedMarriageChild : MixedMarriageChildRoute c → TransferByCanon112p1 c

def IdentifiedRouteByCanon112p1 (c : ChurchTransferCase) : Prop :=
  ApostolicPermissionRoute c ∨ (∃ spouse marriage act time,
    SpouseDeclarationRoute c spouse marriage act time) ∨
    TransferredParentChildRoute c ∨ MixedMarriageChildRoute c

theorem canon112p1_transfer_iff_identified_route (c : ChurchTransferCase) :
    TransferByCanon112p1 c ↔ IdentifiedRouteByCanon112p1 c := by
  constructor
  · intro transfer
    cases transfer with
    | apostolicPermission permission => exact Or.inl permission
    | spouseDeclaration spouse marriage act time route =>
      exact Or.inr (Or.inl ⟨spouse, marriage, act, time, route⟩)
    | childOfTransferredParent route => exact Or.inr (Or.inr (Or.inl route))
    | mixedMarriageChild route => exact Or.inr (Or.inr (Or.inr route))
  · intro route
    rcases route with permission | ⟨spouse, marriage, act, time, route⟩ | child | mixed
    · exact .apostolicPermission permission
    · exact .spouseDeclaration spouse marriage act time route
    · exact .childOfTransferredParent child
    · exact .mixedMarriageChild mixed

theorem apostolic_permission_identifies_person_and_target_church
    (c : ChurchTransferCase) (act : ActId)
    (selected : c.apostolicPermission = some act)
    (permission : c.permissionFor act c.person c.targetChurch)
    (see : c.permissionFromSee act c.apostolicSee)
    (obtained : c.obtainedPermissionBy act c.person c.groundAt) :
    TransferByCanon112p1 c :=
  .apostolicPermission ⟨act, selected, permission, see, obtained⟩

theorem spouse_declaration_must_target_spouses_church
    (c : ChurchTransferCase) (spouse : PhysicalPersonId) (marriage : EventId)
    (act : ActId) (time : Instant)
    (different : ¬ c.ascribedAt spouse c.targetChurch time) :
    ¬ SpouseDeclarationRoute c spouse marriage act time := by
  intro route
  exact different route.2.2.2.1

theorem spouse_declaration_during_marriage_supplies_transfer_route
    (c : ChurchTransferCase) (spouse : PhysicalPersonId) (marriage : EventId)
    (act : ActId) (time : Instant)
    (route : SpouseDeclarationRoute c spouse marriage act time) :
    TransferByCanon112p1 c :=
  .spouseDeclaration spouse marriage act time route

theorem child_of_transferred_parent_supplies_transfer_route
    (c : ChurchTransferCase) (route : TransferredParentChildRoute c) :
    TransferByCanon112p1 c :=
  .childOfTransferredParent route

theorem mixed_marriage_child_of_transferred_catholic_parent_supplies_route
    (c : ChurchTransferCase) (route : MixedMarriageChildRoute c) :
    TransferByCanon112p1 c :=
  .mixedMarriageChild route

def PriorTransferAt (c : ChurchTransferCase) (now : Instant) : Prop :=
  ∃ time, c.groundAt.tick ≤ time.tick ∧ time.tick ≤ now.tick ∧
    c.previousTransferEffect c.person c.currentChurch c.targetChurch time

/-- Eligibility to return, separate from a subsequent declaration. -/
def MayReturnToLatinAfterMarriageByCanon112n2
    (c : ChurchTransferCase) (now : Instant) : Prop :=
  PriorTransferAt c now ∧
  ∃ spouse marriage act time ended,
    SpouseDeclarationRoute c spouse marriage act time ∧
    c.marriageEndedAt marriage = some ended ∧
    time.tick ≤ ended.tick ∧ ended.tick ≤ now.tick

def MayReturnAtFourteenByCanon112n3 (c : ChurchTransferCase) (now : Instant) : Prop :=
  PriorTransferAt c now ∧
  (TransferredParentChildRoute c ∨ MixedMarriageChildRoute c) ∧
  ∃ age, c.facts.ageAt c.person now = some age ∧ 14 ≤ age.completedYears

theorem child_under_fourteen_cannot_use_fourteen_year_return_route
    (c : ChurchTransferCase) (now : Instant)
    (under : ∀ age, c.facts.ageAt c.person now = some age →
      age.completedYears < 14) :
    ¬ MayReturnAtFourteenByCanon112n3 c now := by
  rintro ⟨_, _, age, recorded, fourteen⟩
  exact (Nat.not_lt_of_ge fourteen) (under age recorded)

/-- Long practice of another rite is not one of the four legal routes. -/
theorem practice_alone_does_not_supply_transfer_route
    (c : ChurchTransferCase)
    (_practice : c.sacramentalPracticeIn c.person c.targetChurch c.groundAt)
    (noPermission : c.apostolicPermission = none)
    (noMarriageDeclaration : c.marriageDeclaration = none)
    (noChildGround : ¬ UnderFourteenAtGround c) :
    ¬ TransferByCanon112p1 c := by
  intro transfer
  cases transfer with
  | apostolicPermission permission =>
    rcases permission with ⟨act, selected, _, _, _⟩
    rw [noPermission] at selected
    cases selected
  | spouseDeclaration _ _ _ _ route =>
    have selected := route.2.2.2.2.1
    rw [noMarriageDeclaration] at selected
    cases selected
  | childOfTransferredParent route => exact noChildGround route.1
  | mixedMarriageChild route => exact noChildGround route.1

theorem identified_under_fourteen_child_of_transferred_parent_has_transfer_route
    (c : ChurchTransferCase) (age : Age) (parent : PhysicalPersonId)
    (recorded : c.facts.ageAt c.person c.groundAt = some age)
    (underFourteen : age.completedYears < 14)
    (parentOf : c.parentOf parent c.person)
    (parentRoute : c.parentTransferUnder112n1Or2 parent c.targetChurch c.groundAt) :
    TransferByCanon112p1 c :=
  .childOfTransferredParent ⟨⟨age, recorded, underFourteen⟩, parent, parentOf, parentRoute⟩

theorem identified_under_fourteen_mixed_marriage_child_has_transfer_route
    (c : ChurchTransferCase) (age : Age) (parent spouse : PhysicalPersonId)
    (marriage : EventId)
    (recorded : c.facts.ageAt c.person c.groundAt = some age)
    (underFourteen : age.completedYears < 14)
    (parentOf : c.parentOf parent c.person)
    (distinct : parent ≠ spouse)
    (marriageOf : c.marriageOf marriage parent spouse)
    (mixed : c.mixedMarriage marriage)
    (ongoing : c.marriageConcludedOrOngoingAt marriage c.groundAt)
    (catholic : c.catholicParty parent)
    (parentTransferred : c.parentLegitimatelyTransferred parent c.targetChurch c.groundAt) :
    TransferByCanon112p1 c :=
  .mixedMarriageChild ⟨⟨age, recorded, underFourteen⟩, parent, spouse, marriage,
    parentOf, distinct, marriageOf, mixed, ongoing, catholic, parentTransferred⟩

theorem mere_practice_with_no_permission_declaration_or_recorded_child_age_cannot_transfer
    (c : ChurchTransferCase)
    (practice : c.sacramentalPracticeIn c.person c.targetChurch c.groundAt)
    (noPermission : c.apostolicPermission = none)
    (noDeclaration : c.marriageDeclaration = none)
    (noAge : c.facts.ageAt c.person c.groundAt = none) :
    ¬ TransferByCanon112p1 c := by
  apply practice_alone_does_not_supply_transfer_route c practice noPermission noDeclaration
  rintro ⟨age, recorded, _⟩
  simp [noAge] at recorded

inductive DeclarationOfficial where
  | localOrdinary (person : SubjectId)
  | properPastor (person : SubjectId)
  | delegatedPriest (person : SubjectId)

structure TransferDeclarationEvidence (transfer : ChurchTransferCase) where
  declaration : ActId
  declarationEvent : EventId
  declaredAt : Instant
  declarationOccurred : transfer.facts.facts.eventOccurred declarationEvent declaredAt
  declarationActor : transfer.facts.facts.participant declaration
    (.physical transfer.person) .actor
  actAtEvent : ActId → EventId → Prop
  actualActEvent : actAtEvent declaration declarationEvent
  declarationOfTransfer : ActId → PhysicalPersonId → ChurchId → Prop
  actualDeclaration : declarationOfTransfer declaration transfer.person transfer.targetChurch
  official : DeclarationOfficial
  officialPerson : PhysicalPersonId
  identifiesOfficial : DeclarationOfficial → PhysicalPersonId → Prop
  officialIdentified : identifiesOfficial official officialPerson
  witnessedByOfficial : DeclarationOfficial → ActId → Prop
  authorizedOfficial : DeclarationOfficial → ChurchId → PhysicalPersonId → Instant → Prop
  witnesses : List PhysicalPersonId
  witnessesDistinct : witnesses.Nodup
  declarantNotWitness : transfer.person ∉ witnesses
  officialNotWitness : officialPerson ∉ witnesses
  witnessed : PhysicalPersonId → ActId → Prop

structure TransferDeclarationCase where
  transfer : ChurchTransferCase
  ordinaryDeclaration : Option (TransferDeclarationEvidence transfer)
  priorTransfer : Option ChurchTransferCase
  rescriptFromSee : ActId → SubjectId → Prop
  rescriptFor : ActId → PhysicalPersonId → ChurchId → Prop
  rescriptChangesEffectTime : ActId → Instant → Prop
  enteredInBaptismRegister : PhysicalPersonId → EventId → ChurchId → Instant → Prop

def ReturnGroundByCanon112 (c : TransferDeclarationCase) : Prop :=
  ∃ previous, c.priorTransfer = some previous ∧
    previous.person = c.transfer.person ∧
    previous.targetChurch = c.transfer.currentChurch ∧
    previous.latinChurch = c.transfer.targetChurch ∧
    (MayReturnToLatinAfterMarriageByCanon112n2 previous c.transfer.groundAt ∨
     MayReturnAtFourteenByCanon112n3 previous c.transfer.groundAt)

def TransferGroundByCanon112 (c : TransferDeclarationCase) : Prop :=
  TransferByCanon112p1 c.transfer ∨ ReturnGroundByCanon112 c

/-- Where the ground is the spouse's declaration itself, the ordinary
form must apply to that declaration, not a different act. -/
def DeclarationGroundByCanon112 (c : TransferDeclarationCase)
    (d : TransferDeclarationEvidence c.transfer) : Prop :=
  ApostolicPermissionRoute c.transfer ∨
  (∃ spouse marriage,
    SpouseDeclarationRoute c.transfer spouse marriage d.declaration d.declaredAt) ∨
  TransferredParentChildRoute c.transfer ∨ MixedMarriageChildRoute c.transfer ∨
  ReturnGroundByCanon112 c

theorem declaration_ground_implies_transfer_ground
    (c : TransferDeclarationCase) (d : TransferDeclarationEvidence c.transfer)
    (ground : DeclarationGroundByCanon112 c d) : TransferGroundByCanon112 c := by
  rcases ground with permission | ⟨spouse, marriage, route⟩ | child | mixed | returned
  · exact Or.inl (.apostolicPermission permission)
  · exact Or.inl (.spouseDeclaration spouse marriage d.declaration d.declaredAt route)
  · exact Or.inl (.childOfTransferredParent child)
  · exact Or.inl (.mixedMarriageChild mixed)
  · exact Or.inr returned

def OrdinaryDeclarationFormByCanon112p3 (c : TransferDeclarationCase)
    (d : TransferDeclarationEvidence c.transfer) : Prop :=
  c.ordinaryDeclaration = some d ∧
  DeclarationGroundByCanon112 c d ∧
  c.transfer.groundAt.tick ≤ d.declaredAt.tick ∧
  d.authorizedOfficial d.official c.transfer.targetChurch c.transfer.person d.declaredAt ∧
  d.witnessedByOfficial d.official d.declaration ∧
  2 ≤ d.witnesses.length ∧
  ∀ p, p ∈ d.witnesses → d.witnessed p d.declaration

def ApplicableRescriptByCanon112p3 (c : TransferDeclarationCase)
    (act : ActId) (time : Instant) : Prop :=
  c.rescriptFromSee act c.transfer.apostolicSee ∧
  c.rescriptFor act c.transfer.person c.transfer.targetChurch ∧
  c.rescriptChangesEffectTime act time ∧ c.transfer.baptizedAt.tick ≤ time.tick

inductive EffectByCanon112p3Latin (c : TransferDeclarationCase) : Instant → Prop where
  | declaration (d : TransferDeclarationEvidence c.transfer) :
      OrdinaryDeclarationFormByCanon112p3 c d →
      (¬ ∃ act time, ApplicableRescriptByCanon112p3 c act time) →
      EffectByCanon112p3Latin c d.declaredAt
  | rescript (act : ActId) (time : Instant) :
      TransferGroundByCanon112 c →
      ApplicableRescriptByCanon112p3 c act time →
      EffectByCanon112p3Latin c time

theorem practice_without_any_legal_ground_does_not_have_effect
    (c : TransferDeclarationCase) (time : Instant)
    (_practice : c.transfer.sacramentalPracticeIn
      c.transfer.person c.transfer.targetChurch c.transfer.groundAt)
    (noGround : ¬ TransferGroundByCanon112 c) :
    ¬ EffectByCanon112p3Latin c time := by
  intro effect
  cases effect with
  | declaration d form _ =>
    exact noGround (declaration_ground_implies_transfer_ground c d form.2.1)
  | rescript _ _ ground _ => exact noGround ground

/-- The duty remains present even when no entry has been made. -/
def BaptismRegisterDutyByCanon112p3Latin (c : TransferDeclarationCase) : Prop :=
  ∃ time, EffectByCanon112p3Latin c time

def BaptismRegisterCompliantByCanon112p3Latin (c : TransferDeclarationCase) : Prop :=
  ∀ time, EffectByCanon112p3Latin c time →
    c.enteredInBaptismRegister c.transfer.person c.transfer.baptism c.transfer.targetChurch time

theorem ordinary_declared_transfer_takes_effect_at_declaration
    (c : TransferDeclarationCase) (d : TransferDeclarationEvidence c.transfer)
    (form : OrdinaryDeclarationFormByCanon112p3 c d)
    (noApplicable : ¬ ∃ act time, ApplicableRescriptByCanon112p3 c act time) :
    EffectByCanon112p3Latin c d.declaredAt :=
  .declaration d form noApplicable

theorem one_witness_does_not_meet_ordinary_declaration_form
    (c : TransferDeclarationCase) (d : TransferDeclarationEvidence c.transfer)
    (p : PhysicalPersonId) (one : d.witnesses = [p]) :
    ¬ OrdinaryDeclarationFormByCanon112p3 c d := by
  intro form
  have enough := form.2.2.2.2.2.1
  rw [one] at enough
  exact (by decide : ¬ 2 ≤ 1) enough

theorem unrecorded_effective_transfer_violates_register_duty
    (c : TransferDeclarationCase) (time : Instant)
    (effect : EffectByCanon112p3Latin c time)
    (unrecorded : ¬ c.enteredInBaptismRegister c.transfer.person
      c.transfer.baptism c.transfer.targetChurch time) :
    BaptismRegisterDutyByCanon112p3Latin c ∧
      ¬ BaptismRegisterCompliantByCanon112p3Latin c := by
  have duty : BaptismRegisterDutyByCanon112p3Latin c := ⟨time, effect⟩
  exact ⟨duty, fun compliant => unrecorded (compliant time effect)⟩

end CanonLaw.Stage4.ChurchAscriptionTransfer
