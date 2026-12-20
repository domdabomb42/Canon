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

/-- The obligation exists before the superior performs the planned act.
Only counsel can be subject to another particular or proper convocation rule. -/
structure GroupConsultRequirement where
  act : ActId
  superior : SubjectId
  group : InstitutionId
  law : VersionId
  kind : ConsultationKind
  applicableRequirement : VersionId → SubjectId → ActId → InstitutionId → ConsultationKind → Prop
  actualRequirement : applicableRequirement law superior act group kind
  alternateSurveyComplete : Prop
  particularOrProperLaw : VersionId → Prop
  applicableAlternate : VersionId → ActId → InstitutionId → Prop
  alternateCounselConvocation : VersionId → ActId → InstitutionId → Prop
  members : List PhysicalPersonId
  distinctMembers : members.Nodup
  belongsToGroup : InstitutionId → PhysicalPersonId → Prop
  allMembers : ∀ p, p ∈ members ↔ belongsToGroup group p

def AlternateCounselLawApplies (c : GroupConsultRequirement) (law : VersionId) : Prop :=
  c.kind = .counsel ∧ c.particularOrProperLaw law ∧
  c.applicableAlternate law c.act c.group ∧ c.alternateCounselConvocation law c.act c.group

def MustConvokeAccordingCanon166For127 (c : GroupConsultRequirement) : Prop :=
  c.kind = .consent ∨ (c.kind = .counsel ∧ c.alternateSurveyComplete ∧
    ¬ ∃ law, AlternateCounselLawApplies c law)

structure GroupConsultCase where
  requirement : GroupConsultRequirement
  facts : CoherentFacts
  act : Act
  occurrence : Event
  coherentAct : actCoherent facts act
  coherentEvent : eventCoherent facts occurrence
  actEvent : act.event = occurrence.id
  sameAct : act.id = requirement.act
  superiorActs : facts.facts.participant act.id requirement.superior .actor
  present : List PhysicalPersonId
  distinctPresent : present.Nodup
  presentMembers : ∀ p, p ∈ present → p ∈ requirement.members
  convocation : Option Event
  presidesOver : SubjectId → InstitutionId → Prop
  called : EventId → PhysicalPersonId → Prop
  callBy : EventId → SubjectId → Prop
  personallyRequired : PhysicalPersonId → Prop
  noticePlace : EventId → PhysicalPersonId → TerritoryId → Prop
  domicileAt : PhysicalPersonId → TerritoryId → Instant → Prop
  quasiDomicileAt : PhysicalPersonId → TerritoryId → Instant → Prop
  residenceAt : PhysicalPersonId → TerritoryId → Instant → Prop
  selectedAlternateLaw : Option VersionId
  alternateProcedureObserved : VersionId → ActId → InstitutionId → Prop
  alternatePrecedenceResolved : VersionId → ActId → InstitutionId → Prop
  consented : List PhysicalPersonId
  distinctConsenters : consented.Nodup
  consentersPresent : ∀ p, p ∈ consented → p ∈ present
  /-- The actual attendance facts may include the superior; the consent
  denominator comprises members eligible under the 1985 interpretation. -/
  actualPresent : ActId → PhysicalPersonId → Prop
  presentComplete : ∀ p, p ∈ present ↔ actualPresent act.id p ∧
    (requirement.kind = .counsel ∨ SubjectId.physical p ≠ requirement.superior)
  superiorCastConsentVote : ActId → SubjectId → Prop
  superiorCastTieBreakVote : ActId → SubjectId → Prop
  consentObtainedBefore : ActId → PhysicalPersonId → Instant → Prop
  consentsComplete : ∀ p, p ∈ consented ↔
    p ∈ present ∧ consentObtainedBefore act.id p occurrence.occurredAt
  askedCounsel : ActId → PhysicalPersonId → Instant → Prop

def GroupConsultCase.kind (c : GroupConsultCase) : ConsultationKind := c.requirement.kind

def GroupConsultCase.members (c : GroupConsultCase) : List PhysicalPersonId := c.requirement.members
def GroupConsultCase.belongsToGroup (c : GroupConsultCase) : InstitutionId → PhysicalPersonId → Prop :=
  c.requirement.belongsToGroup
theorem GroupConsultCase.allMembers (c : GroupConsultCase) (p : PhysicalPersonId) :
    p ∈ c.members ↔ c.belongsToGroup c.requirement.group p :=
  c.requirement.allMembers p

def ConvokedAccordingCanon166For127 (c : GroupConsultCase) : Prop :=
  ∃ event chair, c.convocation = some event ∧ eventCoherent c.facts event ∧
    event.occurredAt.tick ≤ c.occurrence.occurredAt.tick ∧
    c.presidesOver chair c.requirement.group ∧ c.callBy event.id chair ∧
    ∀ p, p ∈ c.members →
      c.called event.id p ∧
      (c.personallyRequired p →
        ∃ place, c.noticePlace event.id p place ∧
          (c.domicileAt p place event.occurredAt ∨
            c.quasiDomicileAt p place event.occurredAt ∨
            c.residenceAt p place event.occurredAt))

def AlternateCounselConvocation (c : GroupConsultCase) : Prop :=
  ∃ law, AlternateCounselLawApplies c.requirement law ∧
    c.alternatePrecedenceResolved law c.act.id c.requirement.group ∧
    c.alternateProcedureObserved law c.act.id c.requirement.group

def ConvocationCompliesByCanon127p1 (c : GroupConsultCase) : Prop :=
  (MustConvokeAccordingCanon166For127 c.requirement ∧ ConvokedAccordingCanon166For127 c) ∨
    AlternateCounselConvocation c

/-- AAS 77 (1985) 771, answer II to the c.127 §1 dubium:
the superior requiring group consent has no vote with the group,
even to break equality. This identifies the subject of the negative
authority rule; temporal applicability remains external. -/
def SuperiorExcludedFromConsentVoteByCanon127p1
    (r : GroupConsultRequirement) (s : SubjectId) : Prop :=
  r.kind = .consent ∧ s = r.superior

def SuperiorVotingCompliesWithCanon127p1Interpretation (c : GroupConsultCase) : Prop :=
  c.kind = .consent →
    ¬ c.superiorCastConsentVote c.act.id c.requirement.superior ∧
    ¬ c.superiorCastTieBreakVote c.act.id c.requirement.superior

theorem superior_not_counted_as_consent_voter
    (c : GroupConsultCase) (kind : c.kind = .consent)
    (p : PhysicalPersonId) (superior : SubjectId.physical p = c.requirement.superior) :
    p ∉ c.consented := by
  intro consented
  have attendee := (c.presentComplete p).mp (c.consentersPresent p consented)
  rcases attendee.2 with counsel | different
  · change c.requirement.kind = .consent at kind
    rw [kind] at counsel
    cases counsel
  · exact different superior

/-- The second sentence expressly sets these local validity conditions.
The separately modeled convocation duty invokes c.166; the consequences
of particular notice defects require separate assessment. -/
def GroupValidityConditionByCanon127p1 (c : GroupConsultCase) : Prop :=
  match c.kind with
  | .consent => HasAbsoluteMajority c.consented.length c.present.length
  | .counsel => ∀ p, p ∈ c.members → c.askedCounsel c.act.id p c.occurrence.occurredAt

theorem group_consent_needs_majority_of_actual_attendees
    (c : GroupConsultCase) (consent : c.kind = .consent)
    (valid : GroupValidityConditionByCanon127p1 c) :
    2 * c.consented.length > c.present.length := by
  unfold GroupValidityConditionByCanon127p1 at valid
  rw [consent] at valid
  exact valid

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
    c.askedCounsel c.act.id p c.occurrence.occurredAt := by
  unfold GroupValidityConditionByCanon127p1 at valid
  rw [counsel] at valid
  exact valid p member

/-- Individual consultation is addressed to each required person as
individual, independently of whether the superior eventually acts. -/
structure IndividualConsultRequirement where
  act : ActId
  superior : SubjectId
  law : VersionId
  kind : ConsultationKind
  requiredByLaw : VersionId → SubjectId → ActId → PhysicalPersonId → ConsultationKind → Prop
  persons : List PhysicalPersonId
  distinctPersons : persons.Nodup
  nonemptyPersons : ∃ p, p ∈ persons
  requiredPersons : ∀ p, p ∈ persons ↔ requiredByLaw law superior act p kind

def IndividualConsultationRequiredByCanon127p2
    (r : IndividualConsultRequirement) (p : PhysicalPersonId) : Prop :=
  p ∈ r.persons

structure IndividualConsultCase where
  requirement : IndividualConsultRequirement
  facts : CoherentFacts
  act : Act
  occurrence : Event
  coherentAct : actCoherent facts act
  coherentEvent : eventCoherent facts occurrence
  actEvent : act.event = occurrence.id
  sameAct : act.id = requirement.act
  superiorActs : facts.facts.participant act.id requirement.superior .actor
  soughtConsentBefore : ActId → PhysicalPersonId → Instant → Prop
  consentedBefore : ActId → PhysicalPersonId → Instant → Prop
  heardCounselBefore : ActId → PhysicalPersonId → Instant → Prop
  opposesAct : ActId → PhysicalPersonId → Prop
  reasonForDeparture : WitnessId → ActId → PhysicalPersonId → Prop
  judgedPrevailingBefore : SubjectId → WitnessId → ActId → PhysicalPersonId → Instant → Prop

def IndividualConsultCase.kind (c : IndividualConsultCase) : ConsultationKind := c.requirement.kind
def IndividualConsultCase.persons (c : IndividualConsultCase) : List PhysicalPersonId := c.requirement.persons
def IndividualConsultCase.superior (c : IndividualConsultCase) : SubjectId := c.requirement.superior

def IndividualConsultCase.soughtConsent (c : IndividualConsultCase) (act : ActId) (person : PhysicalPersonId) : Prop :=
  c.soughtConsentBefore act person c.occurrence.occurredAt

def IndividualConsultCase.consented (c : IndividualConsultCase) (act : ActId) (person : PhysicalPersonId) : Prop :=
  c.consentedBefore act person c.occurrence.occurredAt

/-- The individual consent requirement needs each actual consent sought
and obtained before the act, including no contrary opinion acted against. -/
def InvalidByCanon127p2i1 (c : IndividualConsultCase) : Prop :=
  c.kind = .consent ∧
    ∃ p, p ∈ c.persons ∧
      (¬ c.soughtConsent c.act.id p ∨ ¬ c.consented c.act.id p ∨ c.opposesAct c.act.id p)

def IndividualConsultCase.heardCounsel (c : IndividualConsultCase) (act : ActId) (person : PhysicalPersonId) : Prop :=
  c.heardCounselBefore act person c.occurrence.occurredAt

def InvalidByCanon127p2i2 (c : IndividualConsultCase) : Prop :=
  c.kind = .counsel ∧ ∃ p, p ∈ c.persons ∧ ¬ c.heardCounsel c.act.id p

def IndividualValidityConditionByCanon127p2
    (c : IndividualConsultCase) : Prop :=
  match c.kind with
  | .consent => ∀ p, p ∈ c.persons →
      c.soughtConsent c.act.id p ∧ c.consented c.act.id p ∧ ¬ c.opposesAct c.act.id p
  | .counsel => ∀ p, p ∈ c.persons → c.heardCounsel c.act.id p

def PrevailingReasonForDeparture (c : IndividualConsultCase) (p : PhysicalPersonId) : Prop :=
  ∃ reason, c.reasonForDeparture reason c.act.id p ∧
    c.judgedPrevailingBefore c.superior reason c.act.id p c.occurrence.occurredAt

/-- Hearing everyone is an express validity condition. Not departing
from counsel absent a reason judged prevailing is a distinct duty,
including unanimous counsel. Actual agreement is not a validity condition. -/
def CounselRespectedByCanon127p2i2 (c : IndividualConsultCase) : Prop :=
  c.kind = .counsel →
    ∀ p, p ∈ c.persons → c.opposesAct c.act.id p → PrevailingReasonForDeparture c p

theorem all_required_consents_supply_canon127_individual_condition
    (c : IndividualConsultCase) (consent : c.kind = .consent)
    (responses : ∀ p, p ∈ c.persons →
      c.soughtConsent c.act.id p ∧ c.consented c.act.id p ∧ ¬ c.opposesAct c.act.id p) :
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
  exact notConsented (valid p member).2.1

theorem contrary_individual_opinion_invalidates_canon127_route
    (c : IndividualConsultCase) (kind : c.kind = .consent)
    (p : PhysicalPersonId) (member : p ∈ c.persons)
    (opposes : c.opposesAct c.act.id p) : InvalidByCanon127p2i1 c :=
  ⟨kind, p, member, Or.inr (Or.inr opposes)⟩

theorem missing_individual_request_invalidates_canon127
    (c : IndividualConsultCase) (kind : c.kind = .consent)
    (p : PhysicalPersonId) (member : p ∈ c.persons)
    (missing : ¬ c.soughtConsent c.act.id p) : InvalidByCanon127p2i1 c :=
  ⟨kind, p, member, Or.inl missing⟩

theorem one_unheard_counsellor_invalidates_canon127_route
    (c : IndividualConsultCase) (counsel : c.kind = .counsel)
    (p : PhysicalPersonId) (member : p ∈ c.persons)
    (unheard : ¬ c.heardCounsel c.act.id p) :
    ¬ IndividualValidityConditionByCanon127p2 c := by
  intro valid
  unfold IndividualValidityConditionByCanon127p2 at valid
  rw [counsel] at valid
  exact unheard (valid p member)

theorem failure_to_hear_individual_invalid_by_canon127
    (c : IndividualConsultCase) (kind : c.kind = .counsel)
    (p : PhysicalPersonId) (member : p ∈ c.persons)
    (unheard : ¬ c.heardCounsel c.act.id p) : InvalidByCanon127p2i2 c :=
  ⟨kind,p,member,unheard⟩

theorem unanimous_opposition_needs_overriding_reason_to_respect_counsel
    (c : IndividualConsultCase) (counsel : c.kind = .counsel)
    (unanimous : ∀ p, p ∈ c.persons → c.opposesAct c.act.id p)
    (respected : CounselRespectedByCanon127p2i2 c)
    (p : PhysicalPersonId) (member : p ∈ c.persons) :
    PrevailingReasonForDeparture c p :=
  respected counsel p member (unanimous p member)

structure ConsultationDutyCase where
  consultation : IndividualConsultRequirement
  gravityRequiresSecrecy : ActId → Prop
  sincereOpinion : PhysicalPersonId → ActId → Prop
  diligentlySecret : PhysicalPersonId → ActId → Prop

def IndividualOpinionDutyByCanon127p3
    (c : ConsultationDutyCase) (p : PhysicalPersonId) : Prop :=
  IndividualConsultationRequiredByCanon127p2 c.consultation p

def IndividualSecrecyDutyByCanon127p3
    (c : ConsultationDutyCase) (p : PhysicalPersonId) : Prop :=
  IndividualOpinionDutyByCanon127p3 c p ∧ c.gravityRequiresSecrecy c.consultation.act

def IndividualDutySatisfiedByCanon127p3
    (c : ConsultationDutyCase) (p : PhysicalPersonId) : Prop :=
  IndividualOpinionDutyByCanon127p3 c p ∧
  c.sincereOpinion p c.consultation.act ∧
  (IndividualSecrecyDutyByCanon127p3 c p → c.diligentlySecret p c.consultation.act)

def MayInsistByCanon127p3 (c : ConsultationDutyCase)
    (s : SubjectId) (p : PhysicalPersonId) : Prop :=
  s = c.consultation.superior ∧ IndividualOpinionDutyByCanon127p3 c p

structure GroupConsultationDutyCase where
  consultation : GroupConsultRequirement
  participatesInConsent : InstitutionId → ActId → PhysicalPersonId → Prop
  gravityRequiresSecrecy : ActId → Prop
  sincereOpinion : PhysicalPersonId → ActId → Prop
  diligentlySecret : PhysicalPersonId → ActId → Prop

/-- All members are asked for counsel. A group consent vote concerns
the actual participating members; the source duty extends to each
person whose opinion is required in that proceeding. -/
def GroupOpinionDutyByCanon127p3
    (c : GroupConsultationDutyCase) (p : PhysicalPersonId) : Prop :=
  p ∈ c.consultation.members ∧
  (c.consultation.kind = .counsel ∨
    (c.consultation.kind = .consent ∧
      c.participatesInConsent c.consultation.group c.consultation.act p))

def GroupSecrecyDutyByCanon127p3
    (c : GroupConsultationDutyCase) (p : PhysicalPersonId) : Prop :=
  GroupOpinionDutyByCanon127p3 c p ∧ c.gravityRequiresSecrecy c.consultation.act

def GroupDutySatisfiedByCanon127p3
    (c : GroupConsultationDutyCase) (p : PhysicalPersonId) : Prop :=
  GroupOpinionDutyByCanon127p3 c p ∧
  c.sincereOpinion p c.consultation.act ∧
  (GroupSecrecyDutyByCanon127p3 c p → c.diligentlySecret p c.consultation.act)

def MayInsistGroupByCanon127p3
    (c : GroupConsultationDutyCase) (s : SubjectId) (p : PhysicalPersonId) : Prop :=
  s = c.consultation.superior ∧ GroupOpinionDutyByCanon127p3 c p

theorem grave_affair_requires_secrecy_from_each_consulted_person
    (c : ConsultationDutyCase) (p : PhysicalPersonId)
    (gravity : c.gravityRequiresSecrecy c.consultation.act)
    (fulfilled : IndividualDutySatisfiedByCanon127p3 c p) :
    c.diligentlySecret p c.consultation.act :=
  fulfilled.2.2 ⟨fulfilled.1,gravity⟩

end CanonLaw.Stage4.RequiredConsultation
