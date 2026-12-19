import CanonLaw.Stage4.CollegialVoting

/-! C.127 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. A law requiring
group or individual consultation is identified. Convocation, asking,
consenting, hearing, majority, sincere response, secrecy and the superior's
eventual act remain separate. These are c.127 validity and duty conditions,
not a general judgment that every other condition of an act is met. -/
namespace CanonLaw.Stage4.RequiredConsultation

open CanonLaw.Ontology
open CanonLaw.Stage4.CollegialVoting

inductive ConsultationKind where | consent | counsel deriving DecidableEq

structure GroupConsultCase where
  facts : CoherentFacts
  act : Act
  occurrence : Event
  coherentAct : actCoherent facts act
  coherentEvent : eventCoherent facts occurrence
  actEvent : act.event = occurrence.id
  superior : SubjectId
  superiorActs : facts.facts.participant act.id superior .actor
  group : InstitutionId
  law : VersionId
  requiredByLaw : VersionId → ActId → InstitutionId → ConsultationKind → Prop
  kind : ConsultationKind
  actualRequirement : requiredByLaw law act.id group kind
  members : List PhysicalPersonId
  distinctMembers : members.Nodup
  present : List PhysicalPersonId
  distinctPresent : present.Nodup
  presentMembers : ∀ p, p ∈ present → p ∈ members
  convocation : Event
  callOccurred : eventCoherent facts convocation
  beforeAct : convocation.occurredAt.tick ≤ occurrence.occurredAt.tick
  called : EventId → PhysicalPersonId → Prop
  callBy : EventId → SubjectId → Prop
  superiorCalled : callBy convocation.id superior
  personallyRequired : PhysicalPersonId → Prop
  noticePlace : PhysicalPersonId → TerritoryId → Prop
  domicileAt : PhysicalPersonId → TerritoryId → Instant → Prop
  quasiDomicileAt : PhysicalPersonId → TerritoryId → Instant → Prop
  residenceAt : PhysicalPersonId → TerritoryId → Instant → Prop
  selectedAlternateLaw : Option VersionId
  alternateCounselConvocation : VersionId → InstitutionId → Prop
  consented : List PhysicalPersonId
  distinctConsenters : consented.Nodup
  consentersPresent : ∀ p, p ∈ consented → p ∈ present
  askedCounsel : ActId → PhysicalPersonId → Prop

def ConvokedAccordingCanon166For127 (c : GroupConsultCase) : Prop :=
  ∀ p, p ∈ c.members →
    c.called c.convocation.id p ∧
    (c.personallyRequired p →
      ∃ place, c.noticePlace p place ∧
        (c.domicileAt p place c.convocation.occurredAt ∨
          c.quasiDomicileAt p place c.convocation.occurredAt ∨
          c.residenceAt p place c.convocation.occurredAt))

def AlternateCounselConvocation (c : GroupConsultCase) : Prop :=
  ∃ law, c.selectedAlternateLaw = some law ∧
    c.alternateCounselConvocation law c.group

def GroupValidityConditionByCanon127p1 (c : GroupConsultCase) : Prop :=
  match c.kind with
  | .consent => ConvokedAccordingCanon166For127 c ∧
      HasAbsoluteMajority c.consented.length c.present.length
  | .counsel =>
      (ConvokedAccordingCanon166For127 c ∨ AlternateCounselConvocation c) ∧
      ∀ p, p ∈ c.members → c.askedCounsel c.act.id p

theorem group_consent_needs_majority_of_actual_attendees
    (c : GroupConsultCase) (consent : c.kind = .consent)
    (valid : GroupValidityConditionByCanon127p1 c) :
    2 * c.consented.length > c.present.length := by
  unfold GroupValidityConditionByCanon127p1 at valid
  rw [consent] at valid
  exact valid.2

theorem half_of_attendees_cannot_supply_group_consent
    (c : GroupConsultCase) (consent : c.kind = .consent)
    (half : 2 * c.consented.length = c.present.length) :
    ¬ GroupValidityConditionByCanon127p1 c := by
  intro valid
  have majority := group_consent_needs_majority_of_actual_attendees c consent valid
  rw [← half] at majority
  exact (Nat.lt_irrefl _) majority

theorem group_counsel_requires_every_member_be_asked
    (c : GroupConsultCase) (counsel : c.kind = .counsel)
    (valid : GroupValidityConditionByCanon127p1 c)
    (p : PhysicalPersonId) (member : p ∈ c.members) :
    c.askedCounsel c.act.id p := by
  unfold GroupValidityConditionByCanon127p1 at valid
  rw [counsel] at valid
  exact valid.2 p member

structure IndividualConsultCase where
  facts : CoherentFacts
  act : Act
  occurrence : Event
  coherentAct : actCoherent facts act
  coherentEvent : eventCoherent facts occurrence
  actEvent : act.event = occurrence.id
  superior : SubjectId
  superiorActs : facts.facts.participant act.id superior .actor
  law : VersionId
  requiredByLaw : VersionId → ActId → PhysicalPersonId → ConsultationKind → Prop
  kind : ConsultationKind
  persons : List PhysicalPersonId
  distinctPersons : persons.Nodup
  requiredPersons : ∀ p, p ∈ persons ↔ requiredByLaw law act.id p kind
  soughtConsent : ActId → PhysicalPersonId → Prop
  consented : ActId → PhysicalPersonId → Prop
  heardCounsel : ActId → PhysicalPersonId → Prop
  opposesAct : ActId → PhysicalPersonId → Prop
  overridingReason : ActId → SubjectId → Prop

def IndividualValidityConditionByCanon127p2
    (c : IndividualConsultCase) : Prop :=
  match c.kind with
  | .consent => ∀ p, p ∈ c.persons →
      c.soughtConsent c.act.id p ∧ c.consented c.act.id p
  | .counsel => ∀ p, p ∈ c.persons → c.heardCounsel c.act.id p

def CounselRespectedByCanon127p2i2 (c : IndividualConsultCase) : Prop :=
  c.kind = .counsel →
    (∃ p, p ∈ c.persons ∧ c.opposesAct c.act.id p) →
    c.overridingReason c.act.id c.superior

theorem all_required_consents_supply_canon127_individual_condition
    (c : IndividualConsultCase) (consent : c.kind = .consent)
    (responses : ∀ p, p ∈ c.persons →
      c.soughtConsent c.act.id p ∧ c.consented c.act.id p) :
    IndividualValidityConditionByCanon127p2 c := by
  unfold IndividualValidityConditionByCanon127p2
  rw [consent]
  exact responses

theorem hearing_each_required_counsellor_supplies_canon127_condition
    (c : IndividualConsultCase) (counsel : c.kind = .counsel)
    (heard : ∀ p, p ∈ c.persons → c.heardCounsel c.act.id p) :
    IndividualValidityConditionByCanon127p2 c := by
  unfold IndividualValidityConditionByCanon127p2
  rw [counsel]
  exact heard

theorem one_missing_individual_consent_invalidates_canon127_route
    (c : IndividualConsultCase) (consent : c.kind = .consent)
    (p : PhysicalPersonId) (member : p ∈ c.persons)
    (notConsented : ¬ c.consented c.act.id p) :
    ¬ IndividualValidityConditionByCanon127p2 c := by
  intro valid
  unfold IndividualValidityConditionByCanon127p2 at valid
  rw [consent] at valid
  exact notConsented (valid p member).2

theorem one_unheard_counsellor_invalidates_canon127_route
    (c : IndividualConsultCase) (counsel : c.kind = .counsel)
    (p : PhysicalPersonId) (member : p ∈ c.persons)
    (unheard : ¬ c.heardCounsel c.act.id p) :
    ¬ IndividualValidityConditionByCanon127p2 c := by
  intro valid
  unfold IndividualValidityConditionByCanon127p2 at valid
  rw [counsel] at valid
  exact unheard (valid p member)

theorem unanimous_opposition_needs_overriding_reason_to_respect_counsel
    (c : IndividualConsultCase) (counsel : c.kind = .counsel)
    (nonempty : ∃ p, p ∈ c.persons)
    (unanimous : ∀ p, p ∈ c.persons → c.opposesAct c.act.id p)
    (respected : CounselRespectedByCanon127p2i2 c) :
    c.overridingReason c.act.id c.superior := by
  rcases nonempty with ⟨p, member⟩
  exact respected counsel ⟨p, member, unanimous p member⟩

structure ConsultationDutyCase where
  consultation : IndividualConsultCase
  gravityRequiresSecrecy : ActId → Prop
  sincereOpinion : PhysicalPersonId → ActId → Prop
  diligentlySecret : PhysicalPersonId → ActId → Prop
  insistedBySuperior : PhysicalPersonId → ActId → Prop

def IndividualDutySatisfiedByCanon127p3
    (c : ConsultationDutyCase) (p : PhysicalPersonId) : Prop :=
  p ∈ c.consultation.persons ∧
  c.sincereOpinion p c.consultation.act.id ∧
  (c.gravityRequiresSecrecy c.consultation.act.id →
    c.diligentlySecret p c.consultation.act.id)

def MayInsistByCanon127p3 (c : ConsultationDutyCase)
    (p : PhysicalPersonId) : Prop :=
  p ∈ c.consultation.persons

structure GroupConsultationDutyCase where
  consultation : GroupConsultCase
  gravityRequiresSecrecy : ActId → Prop
  sincereOpinion : PhysicalPersonId → ActId → Prop
  diligentlySecret : PhysicalPersonId → ActId → Prop

def GroupDutySatisfiedByCanon127p3
    (c : GroupConsultationDutyCase) (p : PhysicalPersonId) : Prop :=
  p ∈ c.consultation.members ∧
  c.sincereOpinion p c.consultation.act.id ∧
  (c.gravityRequiresSecrecy c.consultation.act.id →
    c.diligentlySecret p c.consultation.act.id)

theorem grave_affair_requires_secrecy_from_each_consulted_person
    (c : ConsultationDutyCase) (p : PhysicalPersonId)
    (gravity : c.gravityRequiresSecrecy c.consultation.act.id)
    (fulfilled : IndividualDutySatisfiedByCanon127p3 c p) :
    c.diligentlySecret p c.consultation.act.id :=
  fulfilled.2.2 gravity

end CanonLaw.Stage4.RequiredConsultation
