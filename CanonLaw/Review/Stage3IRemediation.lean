import CanonLaw.Review.Stage3GPilots

namespace CanonLaw.Ontology.Stage3IRemediation

open CanonLaw.Ontology
open CanonLaw.Ontology.Stage3GPilots

def pilotEventAt (e : EventId) : Option Instant :=
  some ⟨e.key.utf8ByteSize⟩

def pilotFacts : FactualModel :=
  { timeLimitedOfficeFacts with
    eventOccurred := fun e t => pilotEventAt e = some t
    participant := fun _ _ _ => True
    ordainedAt := fun _ _ => True }

def pilotModel : CoherentFacts where
  facts := pilotFacts
  ageAt := fun _ _ => some ⟨30⟩
  eventAt := pilotEventAt
  actEvent := fun _ => some ⟨"celebration"⟩
  relatedEvent := fun a e => a = ⟨"marriage"⟩ ∧ e = ⟨"consent"⟩
  occurrence_iff := by intro e t; rfl

def positiveAgeCase : AgeCase where
  person := ⟨"p"⟩
  instant := ⟨11⟩
  age := ⟨30⟩
  model := pilotModel
  age_matches := rfl
  habitualLackReason := false

theorem age_case_exists : ∃ c : AgeCase, c.age.completedYears = 30 :=
  ⟨positiveAgeCase, rfl⟩

theorem incompatible_ages_rejected (a b : AgeCase)
    (hp : a.person = b.person) (ht : a.instant = b.instant)
    (hm : a.model = b.model) (ha : a.age.completedYears = 5)
    (hb : b.age.completedYears = 30) : False := by
  have equal := same_model_same_age a b hp ht hm
  have years := congrArg Age.completedYears equal
  rw [ha, hb] at years
  cases years

def positiveMarriageCase : MarriageCase where
  parties := (⟨"p"⟩, ⟨"q"⟩)
  act := ⟨⟨"marriage"⟩, ⟨"celebration"⟩⟩
  consentEvent := ⟨⟨"consent"⟩, ⟨7⟩⟩
  celebrationEvent := ⟨⟨"celebration"⟩, ⟨11⟩⟩
  instant := ⟨11⟩
  ages := (⟨30⟩, ⟨30⟩)
  model := pilotModel
  act_event := rfl
  act_coherent := rfl
  consent_related := ⟨rfl, rfl⟩
  consent_coherent := rfl
  celebration_coherent := rfl
  case_time := rfl
  first_age := rfl
  second_age := rfl
  first_participates := trivial
  second_participates := trivial
  mutualConsent := true
  manifested := true
  competentAssistant := true
  witnesses := 2
  impediment := .unknown
  dispensation := .unknown
  evidence := conflictingExample
  typedEvidence := conflictingTypedReports
    (.participant ⟨"marriage"⟩ (.physical ⟨"p"⟩) .actor)
  claim := ⟨"consent"⟩

theorem concrete_marriage_typed_evidence (positive negative : EvidenceItem) :
    let c := positiveMarriageCase
    let claim := FactualClaim.participant c.act.id (.physical c.parties.1) .actor
    c.typedEvidence.reported ⟨positive, claim, .positive⟩ ∧
    c.typedEvidence.reported ⟨negative, claim, .negative⟩ ∧
    claim.holds c.model.facts :=
  marriage_typed_participation_with_conflicting_reports positiveMarriageCase rfl
    positive negative

theorem coherent_marriage_allows_distinct_consent_time :
    positiveMarriageCase.consentEvent.occurredAt ≠
      positiveMarriageCase.celebrationEvent.occurredAt := by decide

theorem same_event_id_two_times_rejected (m : CoherentFacts)
    (e : EventId) (h0 : m.facts.eventOccurred e ⟨0⟩)
    (h1 : m.facts.eventOccurred e ⟨1⟩) : False := by
  have h := event_unique m e ⟨0⟩ ⟨1⟩ h0 h1
  cases h

theorem unrelated_celebration_rejected (c : MarriageCase)
    (wrong : c.act.event ≠ c.celebrationEvent.id) : False :=
  wrong c.act_event

theorem unrelated_consent_rejected (c : MarriageCase)
    (wrong : ¬ c.model.relatedEvent c.act.id c.consentEvent.id) : False :=
  wrong c.consent_related

def siblingLine (Parent : PhysicalPersonId → PhysicalPersonId → Prop)
    (irreflexive : ∀ p, ¬ Parent p p)
    (acyclic : ∀ p path, parentPath Parent p path → p ∉ path)
    (root a b : PhysicalPersonId) (parentA : Parent root a)
    (parentB : Parent root b) (distinct : a ≠ b) : ValidatedLine where
  Parent := Parent
  parent_irreflexive := irreflexive
  parent_acyclic := acyclic
  root := root
  first := a
  second := b
  line := .collateral a [] b []
  valid := by
    have rootNeA : root ≠ a := by
      intro h
      subst a
      exact irreflexive root parentA
    have rootNeB : root ≠ b := by
      intro h
      subst b
      exact irreflexive root parentB
    refine ⟨rfl, rfl, distinct, parentA, parentB, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by simpa only [List.mem_singleton] using rootNeA,
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    · exact List.nodup_cons.mpr ⟨by simpa only [List.mem_singleton] using rootNeB,
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    · intro p hp hq
      simp only [List.mem_singleton] at hp hq
      exact distinct (hp.symm.trans hq)

theorem validated_sibling_case_exists
    (Parent : PhysicalPersonId → PhysicalPersonId → Prop)
    (irreflexive : ∀ p, ¬ Parent p p)
    (acyclic : ∀ p path, parentPath Parent p path → p ∉ path)
    (root a b : PhysicalPersonId) (parentA : Parent root a)
    (parentB : Parent root b) (distinct : a ≠ b) :
    let v := siblingLine Parent irreflexive acyclic root a b parentA parentB distinct
    v.first ≠ v.second ∧ nonDispensableClassification v = true := by
  exact ⟨distinct, validated_siblings_nondispensable _ rfl⟩

def concreteParent (x y : PhysicalPersonId) : Prop :=
  x.key.utf8ByteSize = 4 ∧ y.key.utf8ByteSize < 3

theorem concrete_parent_irreflexive (p : PhysicalPersonId) :
    ¬ concreteParent p p := by
  intro h
  have h4 := h.1
  have hlt := h.2
  rw [h4] at hlt
  exact (by decide : ¬ 4 < 3) hlt

theorem concrete_siblings_distinct :
    (⟨"a"⟩ : PhysicalPersonId) ≠ ⟨"bb"⟩ := by
  intro h
  have sizes := congrArg (fun p : PhysicalPersonId => p.key.utf8ByteSize) h
  cases sizes

theorem concrete_parent_acyclic (p : PhysicalPersonId)
    (path : List PhysicalPersonId) (h : parentPath concreteParent p path) :
    p ∉ path := by
  cases path with
  | nil => simp
  | cons child rest =>
    cases rest with
    | nil =>
      intro member
      simp only [List.mem_singleton] at member
      subst child
      exact concrete_parent_irreflexive p h
    | cons next tail =>
      have firstEdge : concreteParent p child :=
        parentPath_first concreteParent p child (next :: tail) h
      have remaining : parentPath concreteParent child (next :: tail) := h.2
      have secondEdge : concreteParent child next :=
        parentPath_first concreteParent child next tail remaining
      have small := firstEdge.2
      rw [secondEdge.1] at small
      exact False.elim ((by decide : ¬ 4 < 3) small)

def concreteSiblingLine : ValidatedLine :=
  siblingLine concreteParent concrete_parent_irreflexive concrete_parent_acyclic
    ⟨"root"⟩ ⟨"a"⟩ ⟨"bb"⟩
    (by change "root".utf8ByteSize = 4 ∧ "a".utf8ByteSize < 3; exact ⟨rfl, by decide⟩)
    (by change "root".utf8ByteSize = 4 ∧ "bb".utf8ByteSize < 3; exact ⟨rfl, by decide⟩)
    concrete_siblings_distinct

theorem concrete_sibling_witness :
    nonDispensableClassification concreteSiblingLine = true :=
  validated_siblings_nondispensable _ rfl

def positiveOfficeCase : OfficeCase where
  holder := ⟨"p"⟩
  office := ⟨"o"⟩
  jurisdiction := ⟨"j"⟩
  instant := ⟨0⟩
  facts := pilotModel
  accordingToLaw := true
  grantedToPerson := false
  notThroughOffice := false

theorem coherent_office_case_exists :
    positiveOfficeCase.facts.facts.officeHeld positiveOfficeCase.holder
      positiveOfficeCase.office positiveOfficeCase.instant ∧
    ¬ positiveOfficeCase.facts.facts.delegatedBy (.physical positiveOfficeCase.holder)
      (.physical positiveOfficeCase.holder) positiveOfficeCase.jurisdiction
      positiveOfficeCase.instant := by
  simp [positiveOfficeCase, pilotModel, pilotFacts, timeLimitedOfficeFacts]

def positivePenalCase : PenalCase where
  accused := ⟨"p"⟩
  allegedAct := ⟨"alleged"⟩
  act := ⟨⟨"alleged"⟩, ⟨"celebration"⟩⟩
  event := ⟨⟨"celebration"⟩, ⟨11⟩⟩
  instant := ⟨11⟩
  age := ⟨30⟩
  model := pilotModel
  act_id := rfl
  act_event := rfl
  act_coherent := rfl
  event_coherent := rfl
  case_time := rfl
  age_matches := rfl
  accused_participates := trivial
  lackReason := false
  graveFearOrNecessity := false
  intrinsicallyEvil := false
  harmfulToSouls := false
  imputability := .unknown
  evidence := conflictingExample
  allegation := ⟨"allegation"⟩

theorem shared_person_time_age_across_pilots :
    positivePenalCase.age = positiveAgeCase.age := by
  exact penal_and_age_case_agree positivePenalCase positiveAgeCase rfl rfl rfl

theorem conflicting_reports_do_not_make_office_fact
    (p : PhysicalPersonId) (o : OfficeId) (a b : EvidenceItem) :
    let claim := FactualClaim.officeHeld p o ⟨1⟩
    (conflictingTypedReports claim).reported ⟨a, claim, .positive⟩ ∧
    (conflictingTypedReports claim).reported ⟨b, claim, .negative⟩ ∧
    ¬ claim.holds timeLimitedOfficeFacts := by
  simp [conflictingTypedReports, FactualClaim.holds, timeLimitedOfficeFacts]

end CanonLaw.Ontology.Stage3IRemediation
