import CanonLaw.Stage4.PersonsAndDomicile

/-! C.96, local witness in
`data/processed/reconciled-candidate-inventory.json`. Baptismal
incorporation, Christian personhood, communion, condition-specific duties
and rights, and a lawfully issued obstructing sanction are separate. -/
namespace CanonLaw.Stage4.BaptismalPersonhood

open CanonLaw.Ontology

inductive EntitlementKind where | right | duty
  deriving DecidableEq

structure BaptismalPersonCase where
  facts : CoherentFacts
  person : PhysicalPersonId
  baptism : Event
  baptismOccurred : eventCoherent facts baptism
  baptizes : EventId → PhysicalPersonId → Prop
  identifiedBaptism : baptizes baptism.id person
  recognizedBaptism : EventId → PhysicalPersonId → Prop
  baptismRecognized : recognizedBaptism baptism.id person
  church : InstitutionId
  isChurchOfChrist : InstitutionId → Prop
  identifiedChurch : isChurchOfChrist church
  assessedAt : Instant
  afterBaptism : baptism.occurredAt.tick ≤ assessedAt.tick
  inCommunion : PhysicalPersonId → InstitutionId → Instant → Prop
  condition : StatusKind
  hasCondition : facts.facts.hasStatus person condition assessedAt
  dutyProperTo : StatusKind → String → Prop
  rightProperTo : StatusKind → String → Prop
  legitimatelyIssued : ActId → Prop
  sanctionOperativeAt : ActId → Instant → Prop
  blocksDutyOrRight : ActId → PhysicalPersonId → EntitlementKind → String → Instant → Prop

def IncorporatedByCanon96 (c : BaptismalPersonCase) : Prop :=
  eventCoherent c.facts c.baptism ∧
  c.baptizes c.baptism.id c.person ∧
  c.recognizedBaptism c.baptism.id c.person ∧
  c.isChurchOfChrist c.church ∧
  c.baptism.occurredAt.tick ≤ c.assessedAt.tick

def ConstitutedPersonByCanon96 (c : BaptismalPersonCase) : Prop :=
  IncorporatedByCanon96 c

def LawfulSanctionBlocks (c : BaptismalPersonCase)
    (kind : EntitlementKind) (entitlement : String) : Prop :=
  ∃ act, c.legitimatelyIssued act ∧
    c.sanctionOperativeAt act c.assessedAt ∧
    c.blocksDutyOrRight act c.person kind entitlement c.assessedAt

def HasProperRightByCanon96 (c : BaptismalPersonCase)
    (right : String) : Prop :=
  ConstitutedPersonByCanon96 c ∧
  c.inCommunion c.person c.church c.assessedAt ∧
  c.rightProperTo c.condition right ∧
  ¬ LawfulSanctionBlocks c .right right

def BearsProperDutyByCanon96 (c : BaptismalPersonCase)
    (duty : String) : Prop :=
  ConstitutedPersonByCanon96 c ∧
  c.inCommunion c.person c.church c.assessedAt ∧
  c.dutyProperTo c.condition duty ∧
  ¬ LawfulSanctionBlocks c .duty duty

theorem coherent_baptism_constitutes_person
    (c : BaptismalPersonCase) : ConstitutedPersonByCanon96 c :=
  ⟨c.baptismOccurred, c.identifiedBaptism, c.baptismRecognized, c.identifiedChurch, c.afterBaptism⟩

theorem absent_communion_blocks_this_right_route_without_erasing_person
    (c : BaptismalPersonCase) (right : String)
    (notCommuning : ¬ c.inCommunion c.person c.church c.assessedAt) :
    ConstitutedPersonByCanon96 c ∧
      ¬ HasProperRightByCanon96 c right :=
  ⟨coherent_baptism_constitutes_person c,
    fun entitlement => notCommuning entitlement.2.1⟩

theorem sanctioned_right_is_blocked_but_other_rights_are_not_inferred_blocked
    (c : BaptismalPersonCase) (right : String)
    (blocked : LawfulSanctionBlocks c .right right) :
    ¬ HasProperRightByCanon96 c right :=
  fun entitlement => entitlement.2.2.2 blocked

end CanonLaw.Stage4.BaptismalPersonhood
