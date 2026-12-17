import CanonLaw

open CanonLaw.Ontology
open CanonLaw.Ontology.FoundationAdapters
open CanonLaw.Ontology.Stage3GPilots
open CanonLaw.Ontology.Stage3IRemediation

-- The Stage 3H raw shapes still admit the original countermodels.
structure RawAgeCase where
  person : PhysicalPersonId
  instant : Instant
  age : Age

example :
    (⟨⟨"p"⟩, ⟨0⟩, ⟨5⟩⟩ : RawAgeCase).age ≠
      (⟨⟨"p"⟩, ⟨0⟩, ⟨30⟩⟩ : RawAgeCase).age := by decide

example :
    (⟨⟨"e"⟩, ⟨0⟩⟩ : Event).id = (⟨⟨"e"⟩, ⟨1⟩⟩ : Event).id ∧
    (⟨⟨"e"⟩, ⟨0⟩⟩ : Event).occurredAt ≠ (⟨⟨"e"⟩, ⟨1⟩⟩ : Event).occurredAt := by decide

example (a : PhysicalPersonId) :
    kinshipMeasure (.collateral a [] a []) = (.collateral, 2) := rfl

-- Corrected interfaces reject these shapes while admitting coherent cases.
example (a b : AgeCase) (hp : a.person = b.person)
    (ht : a.instant = b.instant) (hm : a.model = b.model)
    (ha : a.age.completedYears = 5) (hb : b.age.completedYears = 30) : False :=
  incompatible_ages_rejected a b hp ht hm ha hb

example (m : CoherentFacts) (e : EventId)
    (h0 : m.facts.eventOccurred e ⟨0⟩)
    (h1 : m.facts.eventOccurred e ⟨1⟩) : False :=
  same_event_id_two_times_rejected m e h0 h1

example (v : ValidatedLine) (a : PhysicalPersonId)
    (h : v.line = .collateral a [] a []) : False :=
  self_collateral_rejected v a h

example : positiveMarriageCase.consentEvent.occurredAt ≠
    positiveMarriageCase.celebrationEvent.occurredAt :=
  coherent_marriage_allows_distinct_consent_time

example (c : MarriageCase)
    (wrong : ¬ c.model.relatedEvent c.act.id c.consentEvent.id) : False :=
  unrelated_consent_rejected c wrong

example (Parent : PhysicalPersonId → PhysicalPersonId → Prop)
    (irreflexive : ∀ p, ¬ Parent p p)
    (acyclic : ∀ p path, parentPath Parent p path → p ∉ path)
    (root a b : PhysicalPersonId) (ha : Parent root a)
    (hb : Parent root b) (distinct : a ≠ b) :
    let v := siblingLine Parent irreflexive acyclic root a b ha hb distinct
    v.first ≠ v.second ∧ nonDispensableClassification v = true :=
  validated_sibling_case_exists Parent irreflexive acyclic root a b ha hb distinct

example : nonDispensableClassification concreteSiblingLine = true :=
  concrete_sibling_witness

example (p : PhysicalPersonId) (o : OfficeId) (a b : EvidenceItem) :
    let claim := FactualClaim.officeHeld p o ⟨1⟩
    (conflictingTypedReports claim).reported ⟨a, claim, .positive⟩ ∧
    (conflictingTypedReports claim).reported ⟨b, claim, .negative⟩ ∧
    ¬ claim.holds timeLimitedOfficeFacts :=
  conflicting_reports_do_not_make_office_fact p o a b

example : positivePenalCase.age = positiveAgeCase.age :=
  shared_person_time_age_across_pilots
