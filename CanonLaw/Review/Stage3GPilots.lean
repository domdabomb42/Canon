import CanonLaw.Core.FoundationAdapters
import CanonLaw.Core.ValidatedKinship
import CanonLaw.BookI.Canon97
import CanonLaw.BookI.Canon98
import CanonLaw.BookI.Canon99
import CanonLaw.BookI.Canon129
import CanonLaw.BookI.Canon131
import CanonLaw.BookIV.Canon1057
import CanonLaw.BookIV.Canon1073
import CanonLaw.BookIV.Canon1078
import CanonLaw.BookIV.Canon1083
import CanonLaw.BookIV.Canon1108
import CanonLaw.BookVI.Canon1322
import CanonLaw.BookVI.Canon1323
import CanonLaw.BookVI.Canon1324

namespace CanonLaw.Ontology.Stage3GPilots

open CanonLaw.Ontology
open CanonLaw.Ontology.FoundationAdapters

/-- Completed years are supplied for this person and instant; no calendar
    conversion is silently chosen. -/
structure AgeCase where
  person : PhysicalPersonId
  instant : Instant
  age : Age
  model : CoherentFacts
  age_matches : model.ageAt person instant = some age
  habitualLackReason : Bool

theorem same_model_same_age (a b : AgeCase)
    (person : a.person = b.person) (instant : a.instant = b.instant)
    (model : a.model = b.model) : a.age = b.age := by
  have hb : a.model.ageAt a.person a.instant = some b.age := by
    rw [person, instant, model]
    exact b.age_matches
  exact age_unique a.model a.person a.instant a.age b.age a.age_matches hb

theorem adult_age_feeds_97_98 (c : AgeCase) :
    CanonLaw.BookI.Canon98.majorFullExerciseRule
      (CanonLaw.BookI.Canon97.major c.age.completedYears) =
      decide (18 ≤ c.age.completedYears) := rfl

theorem age_brackets_do_not_overlap (c : AgeCase) :
    ¬ (CanonLaw.BookVI.Canon1323.ageExemption c.age.completedYears = true ∧
       CanonLaw.BookVI.Canon1324.minorMitigation c.age.completedYears = true) := by
  intro h
  have young : c.age.completedYears < 16 := by
    simpa [CanonLaw.BookVI.Canon1323.ageExemption] using h.1
  have older : 16 ≤ c.age.completedYears := by
    have hm := h.2
    simp [CanonLaw.BookVI.Canon1324.minorMitigation] at hm
    exact hm.1
  exact (Nat.not_lt_of_ge older) young

theorem adult_assimilation_without_infant_age (c : AgeCase)
    (adult : c.age.completedYears = 30)
    (lack : c.habitualLackReason = true) :
    CanonLaw.BookI.Canon97.infant c.age.completedYears = false ∧
    CanonLaw.BookI.Canon99.assimilatedToInfant c.habitualLackReason = true ∧
    CanonLaw.BookVI.Canon1322.offenceIncapacity c.habitualLackReason = true := by
  simp [adult, lack, CanonLaw.BookI.Canon97.infant,
    CanonLaw.BookI.Canon99.assimilatedToInfant,
    CanonLaw.BookVI.Canon1322.offenceIncapacity]

/-- A supplied genealogical line is shared by degree arithmetic and the
    Canon 1078 local consanguinity exclusion. -/
structure KinshipCase where
  relationship : ValidatedLine

theorem kinship_case_distinct (c : KinshipCase)
    (h : c.relationship.line = .collateral c.relationship.first [] c.relationship.second []) :
    c.relationship.first ≠ c.relationship.second :=
  validated_collateral_distinct c.relationship h

/-- Raw path-length arithmetic beside a local Boolean truth table. This does
    not validate that `a` and `b` are siblings or decide dispensation. -/
theorem raw_collateral_measure_and_boolean_example (a b : PhysicalPersonId) :
    kinshipMeasure (CanonLaw.BookI.Kinship.Line.collateral a [] b []) =
      (.collateral, 2) ∧
    CanonLaw.BookIV.Canon1078.nonDispensableConsanguinity false true = true ∧
    CanonLaw.BookIV.Canon1078.ordinaryImpedimentDispensationGate
      true true true true false = false := by
  exact ⟨rfl, by decide, by decide⟩

theorem collateral_degree_symmetric (a b : PhysicalPersonId)
    (xs ys : List PhysicalPersonId) :
    kinshipMeasure (.collateral a xs b ys) =
      kinshipMeasure (.collateral b ys a xs) :=
  CanonLaw.BookI.Kinship.collateral_symmetric a b xs ys

/-- One act, two parties, a consent event, and separately classified inputs.
    Evidence is retained even when it conflicts. -/
structure MarriageCase where
  parties : PhysicalPersonId × PhysicalPersonId
  act : Act
  consentEvent : Event
  celebrationEvent : Event
  instant : Instant
  ages : Age × Age
  model : CoherentFacts
  act_event : act.event = celebrationEvent.id
  act_coherent : actCoherent model act
  consent_related : model.relatedEvent act.id consentEvent.id
  consent_coherent : eventCoherent model consentEvent
  celebration_coherent : eventCoherent model celebrationEvent
  case_time : instant = celebrationEvent.occurredAt
  first_age : model.ageAt parties.1 instant = some ages.1
  second_age : model.ageAt parties.2 instant = some ages.2
  first_participates : model.facts.participant act.id (.physical parties.1) .actor
  second_participates : model.facts.participant act.id (.physical parties.2) .actor
  mutualConsent : Bool
  manifested : Bool
  competentAssistant : Bool
  witnesses : Nat
  impediment : CanonLaw.LocalJudgments.Evidence
  dispensation : CanonLaw.LocalJudgments.Evidence
  evidence : EvidenceModel
  typedEvidence : TypedEvidenceModel
  claim : PropositionKey

theorem marriage_typed_participation_with_conflicting_reports (c : MarriageCase)
    (h : c.typedEvidence = conflictingTypedReports
      (.participant c.act.id (.physical c.parties.1) .actor))
    (positive negative : EvidenceItem) :
    let claim := FactualClaim.participant c.act.id (.physical c.parties.1) .actor
    c.typedEvidence.reported ⟨positive, claim, .positive⟩ ∧
    c.typedEvidence.reported ⟨negative, claim, .negative⟩ ∧
    claim.holds c.model.facts := by
  rw [h]
  exact ⟨rfl, rfl, c.first_participates⟩

theorem marriage_event_identity_coherent (c : MarriageCase)
    (same : c.consentEvent.id = c.celebrationEvent.id) :
    c.consentEvent.occurredAt = c.instant := by
  have h := coherent_event_records_agree c.model c.consentEvent c.celebrationEvent
    same c.consent_coherent c.celebration_coherent
  exact h.trans c.case_time.symm

/-- Local Boolean truth table, not a marriage-validity judgment. -/
theorem marriage_age_and_form_independent :
    CanonLaw.BookIV.Canon1083.ordinaryAgeValidityGate 16 14 = true ∧
    CanonLaw.BookIV.Canon1108.ordinaryFormGate false 2 = false ∧
    CanonLaw.BookIV.Canon1057.consentFormationGate true false true = false := by decide

theorem marriage_shared_case (c : MarriageCase)
    (ages : CanonLaw.BookIV.Canon1083.ordinaryAgeValidityGate
      c.ages.1.completedYears c.ages.2.completedYears = true)
    (consent : c.mutualConsent = false) :
    CanonLaw.BookIV.Canon1083.ordinaryAgeValidityGate
      c.ages.1.completedYears c.ages.2.completedYears = true ∧
    CanonLaw.BookIV.Canon1057.consentFormationGate true c.mutualConsent c.manifested = false := by
  constructor
  · exact ages
  · simp [CanonLaw.BookIV.Canon1057.consentFormationGate, consent]

theorem marriage_unknown_dispensation_not_negative (c : MarriageCase)
    (h : c.dispensation = .unknown) :
    evidenceValue c.dispensation = none := by simp [h, evidenceValue]

theorem marriage_conflicting_claims_without_finding (c : MarriageCase)
    (h : c.evidence = conflictingExample) (pos neg : EvidenceItem)
    (finding : Finding) :
    c.evidence.supports pos c.claim ∧ c.evidence.refutes neg c.claim ∧
      ¬ c.evidence.acceptedFinding finding := by
  rw [h]
  simp [conflictingExample]

/-- Officeholding and delegation are time-indexed facts. The Boolean inputs
    for legal qualification and delegated power are separately adjudicated. -/
structure OfficeCase where
  holder : PhysicalPersonId
  office : OfficeId
  jurisdiction : JurisdictionId
  instant : Instant
  facts : CoherentFacts
  accordingToLaw : Bool
  grantedToPerson : Bool
  notThroughOffice : Bool

theorem officeholder_and_delegation_are_distinct (c : OfficeCase)
    (held : c.facts.facts.officeHeld c.holder c.office c.instant)
    (grantor : SubjectId)
    (delegated : c.facts.facts.delegatedBy grantor (.physical c.holder) c.jurisdiction c.instant) :
    c.facts.facts.officeHeld c.holder c.office c.instant ∧
      c.facts.facts.delegatedBy grantor (.physical c.holder) c.jurisdiction c.instant :=
  ⟨held, delegated⟩

/-- Local Boolean truth table; officeholding itself is not a premise here. -/
theorem officeholding_does_not_supply_legal_qualification :
    CanonLaw.BookI.Canon129.governanceQualification true false = false ∧
    CanonLaw.BookI.Canon131.delegatedPower true false = false := by decide

def timeLimitedOfficeFacts : FactualModel where
  memberOf := fun _ _ _ => False
  hasStatus := fun _ _ _ => False
  officeHeld := fun _ _ t => t.tick = 0
  ordainedAt := fun _ _ => False
  delegatedBy := fun _ _ _ _ => False
  residesIn := fun _ _ _ => False
  relatedByBlood := fun _ _ _ => False
  marriedAt := fun _ _ _ => False
  participant := fun _ _ _ => False
  eventOccurred := fun _ _ => False

theorem officeholding_is_time_specific (p : PhysicalPersonId) (o : OfficeId) :
    timeLimitedOfficeFacts.officeHeld p o ⟨0⟩ ∧
    ¬ timeLimitedOfficeFacts.officeHeld p o ⟨1⟩ ∧
    ¬ timeLimitedOfficeFacts.delegatedBy (.physical p) (.physical p) ⟨"j"⟩ ⟨0⟩ := by
  simp [timeLimitedOfficeFacts]

theorem office_shared_case (c : OfficeCase)
    (held : c.facts.facts.officeHeld c.holder c.office c.instant)
    (ordained : c.facts.facts.ordainedAt c.holder c.instant)
    (law : c.accordingToLaw = true) :
    c.facts.facts.officeHeld c.holder c.office c.instant ∧
      c.facts.facts.ordainedAt c.holder c.instant ∧
      CanonLaw.BookI.Canon129.governanceQualification true c.accordingToLaw = true := by
  exact ⟨held, ordained, by simp [CanonLaw.BookI.Canon129.governanceQualification, law]⟩

/-- An allegation and classified imputability inputs share a person, act and
    instant; their legal consequences remain separate local fragments. -/
structure PenalCase where
  accused : PhysicalPersonId
  allegedAct : ActId
  act : Act
  event : Event
  instant : Instant
  age : Age
  model : CoherentFacts
  act_id : act.id = allegedAct
  act_event : act.event = event.id
  act_coherent : actCoherent model act
  event_coherent : eventCoherent model event
  case_time : instant = event.occurredAt
  age_matches : model.ageAt accused instant = some age
  accused_participates : model.facts.participant allegedAct (.physical accused) .actor
  lackReason : Bool
  graveFearOrNecessity : Bool
  intrinsicallyEvil : Bool
  harmfulToSouls : Bool
  imputability : CanonLaw.LocalJudgments.Evidence
  evidence : EvidenceModel
  allegation : PropositionKey

theorem penal_and_age_case_agree (p : PenalCase) (a : AgeCase)
    (samePerson : p.accused = a.person) (sameTime : p.instant = a.instant)
    (sameModel : p.model = a.model) : p.age = a.age := by
  have ha : p.model.ageAt p.accused p.instant = some a.age := by
    rw [samePerson, sameTime, sameModel]
    exact a.age_matches
  exact age_unique p.model p.accused p.instant p.age a.age p.age_matches ha

/-- Shared person, instant and model carry one classified age into three
    local gates. This is not a capacity or penalty judgment. -/
theorem shared_minor_age_local_gates (p : PenalCase) (a : AgeCase)
    (samePerson : p.accused = a.person) (sameTime : p.instant = a.instant)
    (sameModel : p.model = a.model)
    (atLeastSixteen : 16 ≤ a.age.completedYears)
    (underEighteen : a.age.completedYears < 18) :
    CanonLaw.BookI.Canon97.minor p.age.completedYears = true ∧
    CanonLaw.BookI.Canon98.minorSubjectToGuardian
      (CanonLaw.BookI.Canon97.minor p.age.completedYears) false = true ∧
    CanonLaw.BookVI.Canon1324.minorMitigation p.age.completedYears = true := by
  have sameAge := penal_and_age_case_agree p a samePerson sameTime sameModel
  rw [sameAge]
  simp [CanonLaw.BookI.Canon97.minor,
    CanonLaw.BookI.Canon98.minorSubjectToGuardian,
    CanonLaw.BookVI.Canon1324.minorMitigation,
    atLeastSixteen, underEighteen]

theorem penal_age_thresholds_partition_minor (years : Nat) (h : years < 18) :
    CanonLaw.BookVI.Canon1323.ageExemption years = true ∨
      CanonLaw.BookVI.Canon1324.minorMitigation years = true := by
  by_cases young : years < 16
  · left; simp [CanonLaw.BookVI.Canon1323.ageExemption, young]
  · right
    simp [CanonLaw.BookVI.Canon1324.minorMitigation, Nat.le_of_not_lt young, h]

/-- Local Boolean truth table, not an adjudicated penalty or exemption. -/
theorem penal_fear_routes_separate :
    CanonLaw.BookVI.Canon1323.fearNecessityExemption true false true = false ∧
    CanonLaw.BookVI.Canon1324.fearNecessityMitigation true true false = true := by decide

theorem penal_shared_case (c : PenalCase)
    (fear : c.graveFearOrNecessity = true)
    (evil : c.intrinsicallyEvil = true)
    (harmless : c.harmfulToSouls = false) :
    CanonLaw.BookVI.Canon1323.fearNecessityExemption
      c.graveFearOrNecessity (!c.intrinsicallyEvil) (!c.harmfulToSouls) = false ∧
    CanonLaw.BookVI.Canon1324.fearNecessityMitigation
      c.graveFearOrNecessity c.intrinsicallyEvil c.harmfulToSouls = true := by
  simp [CanonLaw.BookVI.Canon1323.fearNecessityExemption,
    CanonLaw.BookVI.Canon1324.fearNecessityMitigation, fear, evil, harmless]

theorem unknown_imputability_stays_unknown (c : PenalCase)
    (h : c.imputability = .unknown) : evidenceValue c.imputability = none := by
  simp [h, evidenceValue]

end CanonLaw.Ontology.Stage3GPilots
