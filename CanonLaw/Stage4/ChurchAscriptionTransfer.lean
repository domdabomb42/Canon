import CanonLaw.Stage4.BaptismalAscription

/-! C.112 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. The inventory has no
English text for §3. Its Latin witness supplies the declaration, witnesses,
rescript exception and baptismal-register annotation. -/
namespace CanonLaw.Stage4.ChurchAscriptionTransfer

open CanonLaw.Ontology
open CanonLaw.Stage4.AscriptionPrescription

structure ChurchTransferCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  currentChurch : ChurchId
  targetChurch : ChurchId
  differentChurch : currentChurch ≠ targetChurch
  isSuiIuris : ChurchId → Prop
  targetSuiIuris : isSuiIuris targetChurch
  apostolicSee : SubjectId
  apostolicPermission : Option ActId
  permissionFor : ActId → PhysicalPersonId → ChurchId → Prop
  permissionFromSee : ActId → SubjectId → Prop
  spouse : PhysicalPersonId
  spouseDifferent : spouse ≠ person
  marriage : EventId
  marriedAt : Instant
  marriageOccurred : facts.facts.eventOccurred marriage marriedAt
  marriageOf : EventId → PhysicalPersonId → PhysicalPersonId → Prop
  actualMarriage : marriageOf marriage person spouse
  spouseChurch : ChurchId
  spouseAscribed : PhysicalPersonId → ChurchId → Instant → Prop
  spouseCurrentChurch : spouseAscribed spouse spouseChurch marriedAt
  marriageDeclaration : Option (ActId × Instant)
  declarationBySpouse : ActId → PhysicalPersonId → ChurchId → Prop
  declarationDuringMarriage : Instant → Prop
  marriageEndedAt : Option Instant
  latinChurch : ChurchId
  returnDeclaration : Option (ActId × Instant)
  declaresReturn : ActId → PhysicalPersonId → ChurchId → Prop
  parent : PhysicalPersonId
  parentOf : PhysicalPersonId → PhysicalPersonId → Prop
  actualParent : parentOf parent person
  baptismOfChild : EventId
  baptizedAt : Instant
  baptismOccurred : facts.facts.eventOccurred baptismOfChild baptizedAt
  ageAt : PhysicalPersonId → Instant → Option Age
  parentLegitimatelyTransferred : PhysicalPersonId → ChurchId → Instant → Prop
  parentTransferUnder112n1Or2 : PhysicalPersonId → ChurchId → Instant → Prop
  mixedMarriage : EventId → Prop
  catholicParty : PhysicalPersonId → Prop
  childReturnDeclaration : Option (ActId × Instant)
  childDeclaresReturn : ActId → PhysicalPersonId → ChurchId → Prop
  sacramentalPracticeIn : PhysicalPersonId → ChurchId → Instant → Prop

inductive TransferByCanon112p1 (c : ChurchTransferCase) : Prop where
  | apostolicPermission (act : ActId) :
      c.apostolicPermission = some act →
      c.permissionFor act c.person c.targetChurch →
      c.permissionFromSee act c.apostolicSee →
      TransferByCanon112p1 c
  | spouseDeclaration (act : ActId) (time : Instant) :
      c.targetChurch = c.spouseChurch →
      c.marriageDeclaration = some (act, time) →
      c.declarationBySpouse act c.person c.targetChurch →
      c.declarationDuringMarriage time →
      c.marriedAt.tick ≤ time.tick →
      TransferByCanon112p1 c
  | childOfTransferredParent :
      (∃ age, c.ageAt c.person c.baptizedAt = some age ∧
        age.completedYears < 14) →
      c.parentTransferUnder112n1Or2 c.parent c.targetChurch c.baptizedAt →
      TransferByCanon112p1 c
  | mixedMarriageChild :
      (∃ age, c.ageAt c.person c.baptizedAt = some age ∧
        age.completedYears < 14) →
      c.mixedMarriage c.marriage →
      c.catholicParty c.parent →
      c.parentLegitimatelyTransferred c.parent c.targetChurch c.baptizedAt →
      TransferByCanon112p1 c

def IdentifiedRouteByCanon112p1 (c : ChurchTransferCase) : Prop :=
  (∃ act, c.apostolicPermission = some act ∧
    c.permissionFor act c.person c.targetChurch ∧
    c.permissionFromSee act c.apostolicSee) ∨
  (∃ act time, c.targetChurch = c.spouseChurch ∧
    c.marriageDeclaration = some (act, time) ∧
    c.declarationBySpouse act c.person c.targetChurch ∧
    c.declarationDuringMarriage time ∧ c.marriedAt.tick ≤ time.tick) ∨
  ((∃ age, c.ageAt c.person c.baptizedAt = some age ∧
    age.completedYears < 14) ∧
    c.parentTransferUnder112n1Or2 c.parent c.targetChurch c.baptizedAt) ∨
  ((∃ age, c.ageAt c.person c.baptizedAt = some age ∧
    age.completedYears < 14) ∧ c.mixedMarriage c.marriage ∧
    c.catholicParty c.parent ∧
    c.parentLegitimatelyTransferred c.parent c.targetChurch c.baptizedAt)

theorem canon112p1_transfer_iff_identified_route (c : ChurchTransferCase) :
    TransferByCanon112p1 c ↔ IdentifiedRouteByCanon112p1 c := by
  constructor
  · intro transfer
    cases transfer with
    | apostolicPermission act selected permission see =>
      exact Or.inl ⟨act, selected, permission, see⟩
    | spouseDeclaration act time same selected declared during afterMarriage =>
      exact Or.inr (Or.inl ⟨act, time, same, selected, declared, during, afterMarriage⟩)
    | childOfTransferredParent under parent =>
      exact Or.inr (Or.inr (Or.inl ⟨under, parent⟩))
    | mixedMarriageChild under mixed catholic parent =>
      exact Or.inr (Or.inr (Or.inr ⟨under, mixed, catholic, parent⟩))
  · intro route
    rcases route with ⟨act, selected, permission, see⟩ |
      ⟨act, time, same, selected, declared, during, afterMarriage⟩ |
      ⟨under, parent⟩ | ⟨under, mixed, catholic, parent⟩
    · exact .apostolicPermission act selected permission see
    · exact .spouseDeclaration act time same selected declared during afterMarriage
    · exact .childOfTransferredParent under parent
    · exact .mixedMarriageChild under mixed catholic parent

theorem apostolic_permission_identifies_person_and_target_church
    (c : ChurchTransferCase) (act : ActId)
    (selected : c.apostolicPermission = some act)
    (permission : c.permissionFor act c.person c.targetChurch)
    (see : c.permissionFromSee act c.apostolicSee) :
    TransferByCanon112p1 c :=
  .apostolicPermission act selected permission see

theorem spouse_declaration_must_target_spouses_church
    (c : ChurchTransferCase)
    (different : c.targetChurch ≠ c.spouseChurch)
    (noPermission : c.apostolicPermission = none)
    (adult : ¬ ∃ age, c.ageAt c.person c.baptizedAt = some age ∧
      age.completedYears < 14) :
    ¬ TransferByCanon112p1 c := by
  intro transfer
  cases transfer with
  | apostolicPermission act selected _ _ =>
    rw [noPermission] at selected
    cases selected
  | spouseDeclaration _ _ same _ _ _ _ => exact different same
  | childOfTransferredParent under _ => exact adult under
  | mixedMarriageChild under _ _ _ => exact adult under

theorem spouse_declaration_during_marriage_supplies_transfer_route
    (c : ChurchTransferCase) (act : ActId) (time : Instant)
    (sameChurch : c.targetChurch = c.spouseChurch)
    (selected : c.marriageDeclaration = some (act, time))
    (declared : c.declarationBySpouse act c.person c.targetChurch)
    (during : c.declarationDuringMarriage time)
    (afterMarriage : c.marriedAt.tick ≤ time.tick) :
    TransferByCanon112p1 c :=
  .spouseDeclaration act time sameChurch selected declared during afterMarriage

theorem child_of_transferred_parent_supplies_transfer_route
    (c : ChurchTransferCase)
    (underFourteen : ∃ age,
      c.ageAt c.person c.baptizedAt = some age ∧ age.completedYears < 14)
    (parentRoute : c.parentTransferUnder112n1Or2
      c.parent c.targetChurch c.baptizedAt) :
    TransferByCanon112p1 c :=
  .childOfTransferredParent underFourteen parentRoute

theorem mixed_marriage_child_of_transferred_catholic_parent_supplies_route
    (c : ChurchTransferCase)
    (underFourteen : ∃ age,
      c.ageAt c.person c.baptizedAt = some age ∧ age.completedYears < 14)
    (mixed : c.mixedMarriage c.marriage)
    (catholic : c.catholicParty c.parent)
    (parentTransferred : c.parentLegitimatelyTransferred
      c.parent c.targetChurch c.baptizedAt) :
    TransferByCanon112p1 c :=
  .mixedMarriageChild underFourteen mixed catholic parentTransferred

def MayReturnToLatinAfterMarriageByCanon112n2
    (c : ChurchTransferCase) : Prop :=
  ∃ ended act returnTime,
    c.marriageEndedAt = some ended ∧
    c.returnDeclaration = some (act, returnTime) ∧
    c.declaresReturn act c.person c.latinChurch ∧
    ended.tick ≤ returnTime.tick

def MayReturnAtFourteenByCanon112n3 (c : ChurchTransferCase) : Prop :=
  ∃ age act time,
    c.ageAt c.person time = some age ∧
    14 ≤ age.completedYears ∧
    c.childReturnDeclaration = some (act, time) ∧
    c.childDeclaresReturn act c.person c.latinChurch

theorem child_under_fourteen_cannot_use_fourteen_year_return_route
    (c : ChurchTransferCase)
    (under : ∀ time age, c.ageAt c.person time = some age →
      age.completedYears < 14) :
    ¬ MayReturnAtFourteenByCanon112n3 c := by
  intro returnRoute
  rcases returnRoute with ⟨age, _, time, ageAt, fourteen, _, _⟩
  exact (Nat.not_lt_of_ge fourteen) (under time age ageAt)

/-- Long practice of another rite is not one of the four legal routes. -/
theorem practice_alone_does_not_supply_transfer_route
    (c : ChurchTransferCase)
    (_practice : c.sacramentalPracticeIn c.person c.targetChurch c.baptizedAt)
    (noPermission : c.apostolicPermission = none)
    (noMarriageDeclaration : c.marriageDeclaration = none)
    (noChildGround : ¬ ∃ age,
      c.ageAt c.person c.baptizedAt = some age ∧
      age.completedYears < 14) :
    ¬ TransferByCanon112p1 c := by
  intro transfer
  cases transfer with
  | apostolicPermission act selected _ _ =>
    rw [noPermission] at selected
    cases selected
  | spouseDeclaration act time _ selected _ _ _ =>
    rw [noMarriageDeclaration] at selected
    cases selected
  | childOfTransferredParent under _ => exact noChildGround under
  | mixedMarriageChild under _ _ _ => exact noChildGround under

theorem identified_under_fourteen_child_of_transferred_parent_has_transfer_route
    (c : ChurchTransferCase) (age : Age)
    (recorded : c.ageAt c.person c.baptizedAt = some age)
    (underFourteen : age.completedYears < 14)
    (parentRoute : c.parentTransferUnder112n1Or2
      c.parent c.targetChurch c.baptizedAt) :
    TransferByCanon112p1 c :=
  .childOfTransferredParent ⟨age, recorded, underFourteen⟩ parentRoute

theorem identified_under_fourteen_mixed_marriage_child_has_transfer_route
    (c : ChurchTransferCase) (age : Age)
    (recorded : c.ageAt c.person c.baptizedAt = some age)
    (underFourteen : age.completedYears < 14)
    (mixed : c.mixedMarriage c.marriage)
    (catholic : c.catholicParty c.parent)
    (parentTransferred : c.parentLegitimatelyTransferred
      c.parent c.targetChurch c.baptizedAt) :
    TransferByCanon112p1 c :=
  .mixedMarriageChild ⟨age, recorded, underFourteen⟩ mixed catholic parentTransferred

theorem mere_practice_with_no_permission_declaration_or_recorded_child_age_cannot_transfer
    (c : ChurchTransferCase)
    (practice : c.sacramentalPracticeIn c.person c.targetChurch c.baptizedAt)
    (noPermission : c.apostolicPermission = none)
    (noDeclaration : c.marriageDeclaration = none)
    (noAge : c.ageAt c.person c.baptizedAt = none) :
    ¬ TransferByCanon112p1 c := by
  apply practice_alone_does_not_supply_transfer_route c practice noPermission noDeclaration
  rintro ⟨age, recorded, _⟩
  simp [noAge] at recorded

inductive DeclarationOfficial where
  | localOrdinary (person : SubjectId)
  | properPastor (person : SubjectId)
  | delegatedPriest (person : SubjectId)

structure TransferDeclarationCase where
  transfer : ChurchTransferCase
  declaration : ActId
  declarationEvent : EventId
  declaredAt : Instant
  declarationOccurred : transfer.facts.facts.eventOccurred
    declarationEvent declaredAt
  declarationActor : transfer.facts.facts.participant declaration
    (.physical transfer.person) .actor
  actAtEvent : ActId → EventId → Prop
  actualActEvent : actAtEvent declaration declarationEvent
  declarationOfTransfer : ActId → PhysicalPersonId → ChurchId → Prop
  actualDeclaration : declarationOfTransfer declaration
    transfer.person transfer.targetChurch
  official : DeclarationOfficial
  witnessedByOfficial : DeclarationOfficial → ActId → Prop
  authorizedOfficial : DeclarationOfficial → PhysicalPersonId → Prop
  witnesses : List PhysicalPersonId
  witnessesDistinct : witnesses.Nodup
  witnessed : PhysicalPersonId → ActId → Prop
  apostolicRescript : Option (ActId × Instant)
  rescriptChangesEffectTime : ActId → Instant → Prop
  enteredInBaptismRegister : PhysicalPersonId → ActId → Prop

def OrdinaryDeclarationFormByCanon112p3
    (c : TransferDeclarationCase) : Prop :=
  TransferByCanon112p1 c.transfer ∧
  c.authorizedOfficial c.official c.transfer.person ∧
  c.witnessedByOfficial c.official c.declaration ∧
  2 ≤ c.witnesses.length ∧
  ∀ p, p ∈ c.witnesses → c.witnessed p c.declaration

inductive EffectByCanon112p3Latin
    (c : TransferDeclarationCase) : Instant → Prop where
  | declaration :
      OrdinaryDeclarationFormByCanon112p3 c →
      c.apostolicRescript = none →
      EffectByCanon112p3Latin c c.declaredAt
  | rescript (act : ActId) (time : Instant) :
      TransferByCanon112p1 c.transfer →
      c.apostolicRescript = some (act, time) →
      c.rescriptChangesEffectTime act time →
      EffectByCanon112p3Latin c time

def BaptismRegisterDutyByCanon112p3Latin
    (c : TransferDeclarationCase) : Prop :=
  (∃ time, EffectByCanon112p3Latin c time) →
    c.enteredInBaptismRegister c.transfer.person c.declaration

theorem ordinary_declared_transfer_takes_effect_at_declaration
    (c : TransferDeclarationCase)
    (form : OrdinaryDeclarationFormByCanon112p3 c)
    (noRescript : c.apostolicRescript = none) :
    EffectByCanon112p3Latin c c.declaredAt :=
  .declaration form noRescript

theorem one_witness_does_not_meet_ordinary_declaration_form
    (c : TransferDeclarationCase) (p : PhysicalPersonId)
    (one : c.witnesses = [p]) :
    ¬ OrdinaryDeclarationFormByCanon112p3 c := by
  intro form
  have enough := form.2.2.2.1
  rw [one] at enough
  exact (by decide : ¬ 2 ≤ 1) enough

theorem unrecorded_effective_transfer_violates_register_duty
    (c : TransferDeclarationCase) (time : Instant)
    (effect : EffectByCanon112p3Latin c time)
    (unrecorded : ¬ c.enteredInBaptismRegister
      c.transfer.person c.declaration) :
    ¬ BaptismRegisterDutyByCanon112p3Latin c := by
  intro duty
  exact unrecorded (duty ⟨time, effect⟩)

end CanonLaw.Stage4.ChurchAscriptionTransfer
