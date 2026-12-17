import CanonLaw.Stage4.JuridicContinuance

/-! Cc.121 and 123, local witness in
`data/processed/reconciled-candidate-inventory.json`. Asset and obligation
identities are separate. Founder/donor intentions and acquired rights are
reviewable constraints on allocations, not presumed to be satisfied. -/
namespace CanonLaw.Stage4.JuridicPatrimony

open CanonLaw.Ontology
open CanonLaw.Stage4.JuridicPersons

structure AssetId where key : String deriving DecidableEq, Repr
structure ObligationId where key : String deriving DecidableEq, Repr

inductive PatrimonialItem where
  | good (id : AssetId)
  | right (id : AssetId)
  | obligation (id : ObligationId)
  deriving DecidableEq

structure PatrimonyModel where
  belongsTo : PatrimonialItem → JuridicPersonId → Instant → Prop
  founderOrDonorRestriction : PatrimonialItem → JuridicPersonId → Prop
  acquiredRightOf : PatrimonialItem → SubjectId → Prop
  respectsFoundersAndDonors : PatrimonialItem → JuridicPersonId → Prop
  respectsAcquiredRights : PatrimonialItem → JuridicPersonId → Prop

structure MergerCase where
  facts : FactualModel
  mergerEvent : EventId
  before : Instant
  after : Instant
  occurred : facts.eventOccurred mergerEvent after
  chronological : before.tick < after.tick
  predecessors : List Entity
  atLeastTwo : 2 ≤ predecessors.length
  predecessorDistinct : (predecessors.map Entity.identity).Nodup
  newEntity : Entity
  newPublic : newEntity.publicity = .publicEntity
  priorPublic : ∀ p, p ∈ predecessors → p.publicity = .publicEntity
  constitutedByMerger : EventId → List JuridicPersonId → JuridicPersonId → Prop
  actualMerger : constitutedByMerger mergerEvent
    (predecessors.map Entity.identity) newEntity.identity
  patrimony : PatrimonyModel

inductive AcquiredByCanon121 (c : MergerCase)
    (item : PatrimonialItem) : Prop where
  | predecessor (p : Entity) :
      p ∈ c.predecessors →
      (∃ id, item = .good id ∨ item = .right id) →
      c.patrimony.belongsTo item p.identity c.before →
      AcquiredByCanon121 c item

inductive AssumedByCanon121 (c : MergerCase)
    (item : PatrimonialItem) : Prop where
  | predecessor (p : Entity) (id : ObligationId) :
      p ∈ c.predecessors → item = .obligation id →
      c.patrimony.belongsTo item p.identity c.before →
      AssumedByCanon121 c item

def LawfulMergerAllocationByCanon121 (c : MergerCase) : Prop :=
  (∀ item, AcquiredByCanon121 c item →
    c.patrimony.belongsTo item c.newEntity.identity c.after) ∧
  (∀ item, AssumedByCanon121 c item →
    c.patrimony.belongsTo item c.newEntity.identity c.after) ∧
  (∀ item, (AcquiredByCanon121 c item ∨ AssumedByCanon121 c item) →
    c.patrimony.respectsFoundersAndDonors item c.newEntity.identity ∧
    c.patrimony.respectsAcquiredRights item c.newEntity.identity)

theorem former_goods_and_rights_are_inherited
    (c : MergerCase) (p : Entity) (listed : p ∈ c.predecessors)
    (item : PatrimonialItem)
    (asset : ∃ id, item = .good id ∨ item = .right id)
    (owned : c.patrimony.belongsTo item p.identity c.before) :
    AcquiredByCanon121 c item :=
  .predecessor p listed asset owned

theorem predecessor_obligations_are_assumed
    (c : MergerCase) (p : Entity) (listed : p ∈ c.predecessors)
    (id : ObligationId)
    (owed : c.patrimony.belongsTo (.obligation id) p.identity c.before) :
    AssumedByCanon121 c (.obligation id) :=
  .predecessor p id listed rfl owed

theorem obligation_cannot_be_acquired_as_a_good
    (c : MergerCase) (id : ObligationId) :
    ¬ AcquiredByCanon121 c (.obligation id) := by
  intro acquired
  cases acquired with
  | predecessor _ _ shape _ =>
    rcases shape with ⟨_, good | right⟩
    · cases good
    · cases right

structure ExtinctionAllocationCase where
  entity : Entity
  patrimony : PatrimonyModel
  extinctAt : Instant
  extinctionEstablished : Prop
  superior : JuridicPersonId
  lawSuccessor : PatrimonialItem → Option JuridicPersonId
  statuteSuccessor : PatrimonialItem → Option JuridicPersonId

inductive PublicSuccessorByCanon123 (c : ExtinctionAllocationCase)
    (item : PatrimonialItem) : JuridicPersonId → Prop where
  | law (p : JuridicPersonId) :
      c.extinctionEstablished →
      c.patrimony.belongsTo item c.entity.identity c.extinctAt →
      c.entity.publicity = .publicEntity →
      c.lawSuccessor item = some p →
      PublicSuccessorByCanon123 c item p
  | statute (p : JuridicPersonId) :
      c.extinctionEstablished →
      c.patrimony.belongsTo item c.entity.identity c.extinctAt →
      c.entity.publicity = .publicEntity →
      c.statuteSuccessor item = some p →
      PublicSuccessorByCanon123 c item p
  | superior :
      c.extinctionEstablished →
      c.patrimony.belongsTo item c.entity.identity c.extinctAt →
      c.entity.publicity = .publicEntity →
      c.lawSuccessor item = none →
      c.statuteSuccessor item = none →
      PublicSuccessorByCanon123 c item c.superior

inductive PrivateSuccessorByCanon123 (c : ExtinctionAllocationCase)
    (item : PatrimonialItem) : JuridicPersonId → Prop where
  | statute (p : JuridicPersonId) :
      c.extinctionEstablished →
      c.patrimony.belongsTo item c.entity.identity c.extinctAt →
      c.entity.publicity = .privateEntity →
      c.statuteSuccessor item = some p →
      PrivateSuccessorByCanon123 c item p

def LawfulExtinctionAllocationByCanon123 (c : ExtinctionAllocationCase) : Prop :=
  ∀ item p, c.patrimony.belongsTo item c.entity.identity c.extinctAt →
    (PublicSuccessorByCanon123 c item p ∨
      PrivateSuccessorByCanon123 c item p) →
    c.patrimony.respectsFoundersAndDonors item p ∧
    c.patrimony.respectsAcquiredRights item p

theorem silent_law_and_statutes_select_immediate_superior
    (c : ExtinctionAllocationCase) (item : PatrimonialItem)
    (extinct : c.extinctionEstablished)
    (owned : c.patrimony.belongsTo item c.entity.identity c.extinctAt)
    (publicEntity : c.entity.publicity = .publicEntity)
    (noLaw : c.lawSuccessor item = none)
    (noStatute : c.statuteSuccessor item = none) :
    PublicSuccessorByCanon123 c item c.superior :=
  .superior extinct owned publicEntity noLaw noStatute

theorem explicit_law_displaces_fallback_to_superior
    (c : ExtinctionAllocationCase) (item : PatrimonialItem)
    (p : JuridicPersonId) (law : c.lawSuccessor item = some p) :
    ¬ (c.lawSuccessor item = none ∧
       PublicSuccessorByCanon123 c item c.superior) := by
  intro h
  rw [law] at h
  cases h.1

theorem private_entity_has_no_public_fallback
    (c : ExtinctionAllocationCase) (item : PatrimonialItem)
    (privateEntity : c.entity.publicity = .privateEntity) :
    ¬ PublicSuccessorByCanon123 c item c.superior := by
  intro successor
  cases successor with
  | law _ _ _ publicEntity _ => simp [privateEntity] at publicEntity
  | statute _ _ _ publicEntity _ => simp [privateEntity] at publicEntity
  | superior _ _ publicEntity _ _ => simp [privateEntity] at publicEntity

theorem unowned_item_has_no_canon123_successor
    (c : ExtinctionAllocationCase) (item : PatrimonialItem)
    (unowned : ¬ c.patrimony.belongsTo item c.entity.identity c.extinctAt)
    (p : JuridicPersonId) :
    ¬ PublicSuccessorByCanon123 c item p ∧
      ¬ PrivateSuccessorByCanon123 c item p := by
  constructor
  · intro successor
    cases successor with
    | law _ _ owned _ _ => exact unowned owned
    | statute _ _ owned _ _ => exact unowned owned
    | superior _ owned _ _ _ => exact unowned owned
  · intro successor
    cases successor with
    | statute _ owned _ _ => exact unowned owned

end CanonLaw.Stage4.JuridicPatrimony
