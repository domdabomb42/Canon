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
  restrictionsSurveyComplete : PatrimonialItem → JuridicPersonId → Prop
  respectsFounderOrDonorRestriction : PatrimonialItem → JuridicPersonId → SubjectId → Instant → Prop
  respectsAcquiredRightOf : PatrimonialItem → SubjectId → SubjectId → Instant → Prop

def PreservesPatrimonialRestrictions (m : PatrimonyModel) (item : PatrimonialItem)
    (source : JuridicPersonId) (recipient : SubjectId) (time : Instant) : Prop :=
  m.restrictionsSurveyComplete item source ∧
  (m.founderOrDonorRestriction item source → m.respectsFounderOrDonorRestriction item source recipient time) ∧
  (∀ holder, m.acquiredRightOf item holder → m.respectsAcquiredRightOf item holder recipient time)

structure MergerCase where
  facts : FactualModel
  mergerEvent : EventId
  before : Instant
  after : Instant
  occurred : facts.eventOccurred mergerEvent after
  chronological : before.tick < after.tick
  immediatePredecessorState : before.tick + 1 = after.tick
  predecessors : List Entity
  atLeastTwo : 2 ≤ predecessors.length
  predecessorDistinct : (predecessors.map Entity.identity).Nodup
  newEntity : Entity
  newDistinct : ∀ p ∈ predecessors, p.identity ≠ newEntity.identity
  juridicPersonalityAt : JuridicPersonId → Instant → Prop
  recognizedPublicAt : JuridicPersonId → Instant → Prop
  newPersonality : juridicPersonalityAt newEntity.identity after
  priorPersonality : ∀ p ∈ predecessors, juridicPersonalityAt p.identity before
  priorPublic : ∀ p ∈ predecessors,
    p.publicity = .publicEntity ∧ recognizedPublicAt p.identity before
  constitutedByMerger : EventId → List JuridicPersonId → JuridicPersonId → Prop
  actualMerger : constitutedByMerger mergerEvent
    (predecessors.map Entity.identity) newEntity.identity
  patrimony : PatrimonyModel
  dicasteryClarificationApplicable : Prop
  nonPatrimonialRightOf : String → JuridicPersonId → Instant → Prop
  dicasteryParishClarificationApplicable : Prop
  isParish : JuridicPersonId → Prop
  suppressedAtUnion : JuridicPersonId → EventId → Prop

/-- Supplemental interpretation in DLT Prot. 18375/2024, section C.1,
conditional on its applicability to the particular union. This is not
an additional textual amendment to c.121. -/
def AcquiredNonPatrimonialRightUnderDLT2024 (c : MergerCase) (right : String) : Prop :=
  c.dicasteryClarificationApplicable ∧
  ∃ p, p ∈ c.predecessors ∧ c.nonPatrimonialRightOf right p.identity c.before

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
  (∀ p ∈ c.predecessors, ∀ item, c.patrimony.belongsTo item p.identity c.before →
    PreservesPatrimonialRestrictions c.patrimony item p.identity (.juridic c.newEntity.identity) c.after)

/-- Particular response DLT Prot.18715/2025, 9 September 2025, concerns
suppressed parishes united with a receiving parish. Acquisition under
the source interpretation is at the merger event itself, not after a
future valuation. This local consequence does not extend the particular
reply to unrelated institutions or certify historical applicability. -/
def ParishUnionUnderDLT2025 (c : MergerCase) : Prop :=
  c.dicasteryParishClarificationApplicable ∧ c.isParish c.newEntity.identity ∧
  (∀ p, p ∈ c.predecessors → c.isParish p.identity ∧ c.suppressedAtUnion p.identity c.mergerEvent)

def ImmediateTransferDutyUnderDLT2025 (c : MergerCase) (item : PatrimonialItem) : Prop :=
  ParishUnionUnderDLT2025 c ∧ AcquiredByCanon121 c item

def ImmediateTransferCompliesWithDLT2025 (c : MergerCase) (item : PatrimonialItem) : Prop :=
  ImmediateTransferDutyUnderDLT2025 c item ∧ c.patrimony.belongsTo item c.newEntity.identity c.after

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
  continuance : JuridicContinuance.ContinuanceCase
  sameEntity : continuance.entity = entity
  before : Instant
  extinctAt : Instant
  chronological : before.tick < extinctAt.tick
  sameAssessment : continuance.assessment = extinctAt
  allocationAssessment : Instant
  assessmentAfterExtinction : extinctAt.tick ≤ allocationAssessment.tick
  actualExtinctionAt : JuridicPersonId → Instant → Prop
  juridicPersonalityAt : JuridicPersonId → Instant → Prop
  recognizedPublicity : JuridicPersonId → Publicity → Instant → Prop
  actualPriorPersonality : juridicPersonalityAt entity.identity before
  priorPublicity : recognizedPublicity entity.identity entity.publicity before
  immediatelySuperior : JuridicPersonId → JuridicPersonId → Instant → Prop
  destinationSurveyComplete : PatrimonialItem → Prop
  applicableLaw : WitnessId → JuridicPersonId → Instant → Prop
  applicableOwnStatute : WitnessId → JuridicPersonId → Instant → Prop
  providesDestination : WitnessId → PatrimonialItem → Prop
  designatesSuccessor : WitnessId → PatrimonialItem → SubjectId → Prop
  destinationResolved : PatrimonialItem → SubjectId → Prop
  privateRightIncludedAsGood : AssetId → Prop
  privateRightsScopeReviewed : Prop
  privateAssociationOfFaithful : Prop
  c326DonorRestriction : PatrimonialItem → JuridicPersonId → Prop
  respectsC326DonorRestriction : PatrimonialItem → JuridicPersonId → SubjectId → Instant → Prop
  patrimonySurveyComplete : Prop
  allocationOccurred : PatrimonialItem → SubjectId → Instant → Prop

def ExtinctionEstablished (c : ExtinctionAllocationCase) : Prop :=
  JuridicContinuance.ExtinctByCanon120p1 c.continuance ∧
    c.actualExtinctionAt c.entity.identity c.extinctAt

def PublicDestinationRule (c : ExtinctionAllocationCase) (item : PatrimonialItem)
    (witness : WitnessId) : Prop :=
  (c.applicableLaw witness c.entity.identity c.extinctAt ∨
    c.applicableOwnStatute witness c.entity.identity c.extinctAt) ∧
  c.providesDestination witness item

def PrivateDestinationRule (c : ExtinctionAllocationCase) (item : PatrimonialItem)
    (witness : WitnessId) : Prop :=
  c.applicableOwnStatute witness c.entity.identity c.extinctAt ∧
    c.providesDestination witness item

def PrivateItemCoveredByCanon123 (c : ExtinctionAllocationCase) (item : PatrimonialItem) : Prop :=
  match item with
  | .good _ => True
  | .obligation _ => True
  | .right id => c.privateRightIncludedAsGood id

inductive PublicSuccessorByCanon123 (c : ExtinctionAllocationCase)
    (item : PatrimonialItem) : SubjectId → Prop where
  | designated (w : WitnessId) (p : SubjectId) :
      ExtinctionEstablished c →
      c.patrimony.belongsTo item c.entity.identity c.before →
      c.entity.publicity = .publicEntity →
      c.destinationSurveyComplete item →
      PublicDestinationRule c item w → c.designatesSuccessor w item p →
      c.destinationResolved item p → PublicSuccessorByCanon123 c item p
  | superior (p : JuridicPersonId) :
      ExtinctionEstablished c →
      c.patrimony.belongsTo item c.entity.identity c.before →
      c.entity.publicity = .publicEntity →
      c.destinationSurveyComplete item →
      (¬ ∃ witness, PublicDestinationRule c item witness) →
      c.immediatelySuperior c.entity.identity p c.extinctAt →
      c.juridicPersonalityAt p c.extinctAt →
      p ≠ c.entity.identity → PublicSuccessorByCanon123 c item (.juridic p)

inductive PrivateSuccessorByCanon123 (c : ExtinctionAllocationCase)
    (item : PatrimonialItem) : SubjectId → Prop where
  | statute (w : WitnessId) (p : SubjectId) :
      ExtinctionEstablished c →
      c.patrimony.belongsTo item c.entity.identity c.before →
      c.entity.publicity = .privateEntity →
      PrivateItemCoveredByCanon123 c item →
      c.destinationSurveyComplete item →
      PrivateDestinationRule c item w → c.designatesSuccessor w item p →
      c.destinationResolved item p → PrivateSuccessorByCanon123 c item p

def CoveredItemByCanon123 (c : ExtinctionAllocationCase) (item : PatrimonialItem) : Prop :=
  c.entity.publicity = .publicEntity ∨
    (c.entity.publicity = .privateEntity ∧ PrivateItemCoveredByCanon123 c item)

/-- The more specific c.326 §2 applies to private associations of the
faithful, independently of c.123's private-statute destination rule. -/
def PreservesPrivateAssociationRightsByCanon326p2 (c : ExtinctionAllocationCase)
    (item : PatrimonialItem) (recipient : SubjectId) (time : Instant) : Prop :=
  c.patrimony.restrictionsSurveyComplete item c.entity.identity ∧
  (c.c326DonorRestriction item c.entity.identity →
    c.respectsC326DonorRestriction item c.entity.identity recipient time) ∧
  (∀ holder, c.patrimony.acquiredRightOf item holder →
    c.patrimony.respectsAcquiredRightOf item holder recipient time)

def LawfulExtinctionAllocationByCanon123 (c : ExtinctionAllocationCase) : Prop :=
  ExtinctionEstablished c ∧ c.patrimonySurveyComplete ∧
  (c.entity.publicity = .privateEntity → c.privateRightsScopeReviewed) ∧
  ∀ item, c.patrimony.belongsTo item c.entity.identity c.before →
    CoveredItemByCanon123 c item →
    (∃ p, PublicSuccessorByCanon123 c item p ∨ PrivateSuccessorByCanon123 c item p) ∧
    ∀ p, (PublicSuccessorByCanon123 c item p ∨ PrivateSuccessorByCanon123 c item p) →
      ∃ time, c.extinctAt.tick ≤ time.tick ∧ time.tick ≤ c.allocationAssessment.tick ∧
        c.allocationOccurred item p time ∧
        (c.entity.publicity = .publicEntity →
          PreservesPatrimonialRestrictions c.patrimony item c.entity.identity p time) ∧
        (c.entity.publicity = .privateEntity → c.privateAssociationOfFaithful →
          PreservesPrivateAssociationRightsByCanon326p2 c item p time)

theorem silent_law_and_statutes_select_immediate_superior
    (c : ExtinctionAllocationCase) (item : PatrimonialItem) (p : JuridicPersonId)
    (extinct : ExtinctionEstablished c)
    (owned : c.patrimony.belongsTo item c.entity.identity c.before)
    (publicEntity : c.entity.publicity = .publicEntity)
    (survey : c.destinationSurveyComplete item)
    (noRule : ¬ ∃ witness, PublicDestinationRule c item witness)
    (immediate : c.immediatelySuperior c.entity.identity p c.extinctAt)
    (personality : c.juridicPersonalityAt p c.extinctAt)
    (distinct : p ≠ c.entity.identity) :
    PublicSuccessorByCanon123 c item (.juridic p) :=
  .superior p extinct owned publicEntity survey noRule immediate personality distinct

theorem explicit_law_displaces_fallback_to_superior
    (c : ExtinctionAllocationCase) (item : PatrimonialItem) (w : WitnessId)
    (rule : PublicDestinationRule c item w) :
    ¬ (¬ ∃ witness, PublicDestinationRule c item witness) :=
  fun silent => silent ⟨w, rule⟩

theorem private_entity_has_no_public_fallback
    (c : ExtinctionAllocationCase) (item : PatrimonialItem) (p : SubjectId)
    (privateEntity : c.entity.publicity = .privateEntity) :
    ¬ PublicSuccessorByCanon123 c item p := by
  intro successor
  cases successor with
  | designated _ _ _ _ publicEntity _ _ _ _ => simp [privateEntity] at publicEntity
  | superior _ _ _ publicEntity _ _ _ _ _ => simp [privateEntity] at publicEntity

theorem unowned_item_has_no_canon123_successor
    (c : ExtinctionAllocationCase) (item : PatrimonialItem)
    (unowned : ¬ c.patrimony.belongsTo item c.entity.identity c.before)
    (p : SubjectId) :
    ¬ PublicSuccessorByCanon123 c item p ∧
      ¬ PrivateSuccessorByCanon123 c item p := by
  constructor
  · intro successor
    cases successor with
    | designated _ _ _ owned _ _ _ _ _ => exact unowned owned
    | superior _ _ owned _ _ _ _ _ _ => exact unowned owned
  · intro successor
    cases successor with
    | statute _ _ _ owned _ _ _ _ _ _ => exact unowned owned

end CanonLaw.Stage4.JuridicPatrimony
