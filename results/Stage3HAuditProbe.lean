import CanonLaw

open CanonLaw.Ontology
open CanonLaw.Ontology.FoundationAdapters
open CanonLaw.Ontology.Stage3GPilots

-- The same person and instant admit incompatible supplied ages.
example :
    (⟨⟨"p"⟩, ⟨0⟩, ⟨5⟩, false⟩ : AgeCase).age ≠
    (⟨⟨"p"⟩, ⟨0⟩, ⟨30⟩, false⟩ : AgeCase).age := by decide

-- An event ID can be assigned two distinct occurrence instants.
example :
    (⟨⟨"e"⟩, ⟨0⟩⟩ : Event).id = (⟨⟨"e"⟩, ⟨1⟩⟩ : Event).id ∧
    (⟨⟨"e"⟩, ⟨0⟩⟩ : Event).occurredAt ≠ (⟨⟨"e"⟩, ⟨1⟩⟩ : Event).occurredAt := by decide

-- A person can be classified as their own second-degree collateral kin.
example (a : PhysicalPersonId) :
    kinshipMeasure (.collateral a [] a []) = (.collateral, 2) := rfl

-- The version-key adapter erases materially different recorded metadata.
example (p : ProvisionId) :
    let v1 : CanonLaw.Versions.Version := ⟨"v", "p", some 1, []⟩
    let v2 : CanonLaw.Versions.Version := ⟨"v", "p", some 2, []⟩
    v1 ≠ v2 ∧ versionWithRecordedKey p v1 = versionWithRecordedKey p v2 := by
  constructor
  · decide
  · rfl

-- The core factual model permits occurrence at both instants for one ID.
def duplicateOccurrence : FactualModel :=
  { timeLimitedOfficeFacts with eventOccurred := fun _ _ => True }
example (e : EventId) :
    duplicateOccurrence.eventOccurred e ⟨0⟩ ∧
    duplicateOccurrence.eventOccurred e ⟨1⟩ := by trivial
