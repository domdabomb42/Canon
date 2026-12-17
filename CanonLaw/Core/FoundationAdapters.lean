import CanonLaw.Core.Standards
import CanonLaw.Core.LocalJudgments
import CanonLaw.BookI.Preliminary
import CanonLaw.BookI.Kinship
import CanonLaw.BookI.Canon4
import CanonLaw.Review.Foundations
import CanonLaw.Review.OfficeAndCapacity
import CanonLaw.Versions.Basic

namespace CanonLaw.Ontology.FoundationAdapters

open CanonLaw.Ontology

def juridicPersonId (p : CanonLaw.JuridicPerson) : JuridicPersonId := ⟨p.key⟩
def legacyJuridicPerson (p : JuridicPersonId) : CanonLaw.JuridicPerson := ⟨p.key⟩
theorem juridic_legacy_roundtrip (p : CanonLaw.JuridicPerson) :
    legacyJuridicPerson (juridicPersonId p) = p := by cases p; rfl
theorem juridic_ontology_roundtrip (p : JuridicPersonId) :
    juridicPersonId (legacyJuridicPerson p) = p := by cases p; rfl
theorem juridic_injective : Function.Injective juridicPersonId := by
  intro a b h
  calc
    a = legacyJuridicPerson (juridicPersonId a) := (juridic_legacy_roundtrip a).symm
    _ = legacyJuridicPerson (juridicPersonId b) := congrArg legacyJuridicPerson h
    _ = b := juridic_legacy_roundtrip b

def canon4Holder : CanonLaw.BookI.Canon4.Holder → SubjectId
  | .physical p => .physical (fromLegacyPerson p)
  | .juridic p => .juridic (juridicPersonId p)
def legacyCanon4Holder : SubjectId → CanonLaw.BookI.Canon4.Holder
  | .physical p => .physical (toLegacyPerson p)
  | .juridic p => .juridic (legacyJuridicPerson p)
theorem canon4_holder_roundtrip (h : CanonLaw.BookI.Canon4.Holder) :
    legacyCanon4Holder (canon4Holder h) = h := by
  cases h with
  | physical p => simp [canon4Holder, legacyCanon4Holder, legacy_person_roundtrip]
  | juridic p => simp [canon4Holder, legacyCanon4Holder, juridic_legacy_roundtrip]
theorem ontology_holder_roundtrip (s : SubjectId) :
    canon4Holder (legacyCanon4Holder s) = s := by
  cases s with
  | physical p => simp [canon4Holder, legacyCanon4Holder, new_person_roundtrip]
  | juridic p => simp [canon4Holder, legacyCanon4Holder, juridic_ontology_roundtrip]

def officeId (o : CanonLaw.Office) : OfficeId := ⟨o.key⟩
def legacyOffice (o : OfficeId) : CanonLaw.Office := ⟨o.key⟩
theorem office_roundtrip (o : CanonLaw.Office) : legacyOffice (officeId o) = o := by cases o; rfl
theorem office_injective : Function.Injective officeId := by
  intro a b h
  calc
    a = legacyOffice (officeId a) := (office_roundtrip a).symm
    _ = legacyOffice (officeId b) := congrArg legacyOffice h
    _ = b := office_roundtrip b

def jurisdictionId (j : CanonLaw.Jurisdiction) : JurisdictionId := ⟨j.key⟩
def legacyJurisdiction (j : JurisdictionId) : CanonLaw.Jurisdiction := ⟨j.key⟩
theorem jurisdiction_roundtrip (j : CanonLaw.Jurisdiction) :
    legacyJurisdiction (jurisdictionId j) = j := by cases j; rfl

def actId (a : CanonLaw.JuridicAct) : ActId := ⟨a.key⟩
def legacyAct (a : ActId) : CanonLaw.JuridicAct := ⟨a.key⟩
theorem act_roundtrip (a : CanonLaw.JuridicAct) : legacyAct (actId a) = a := by cases a; rfl

/-- Only role labels with an exact status field are interpreted. Other labels
    remain unresolved; `none` is not an established negative fact. -/
def roleAtPartial (m : FactualModel) (r : CanonLaw.RoleAssignment)
    (t : Instant) : Option Prop :=
  match r.role with
  | .cleric => some (m.hasStatus (fromLegacyPerson r.person) .cleric t)
  | .religious => some (m.hasStatus (fromLegacyPerson r.person) .religious t)
  | .lay => some (m.hasStatus (fromLegacyPerson r.person) .lay t)
  | _ => none

/-- Compatibility name with the corrected partial return type. -/
abbrev roleAt := roleAtPartial

theorem cleric_role_compatibility (m : FactualModel) (p : CanonLaw.Person) (t : Instant) :
    roleAtPartial m ⟨p, .cleric⟩ t =
      some (m.hasStatus (fromLegacyPerson p) .cleric t) := rfl

theorem unsupported_role_unresolved (m : FactualModel) (p : CanonLaw.Person)
    (t : Instant) : roleAtPartial m ⟨p, .bishop⟩ t = none := rfl

/-- A positive office claim is only a supplied factual relation. -/
def holdsLegacyOffice (m : FactualModel) (p : CanonLaw.Person)
    (o : CanonLaw.Office) (t : Instant) : Prop :=
  m.officeHeld (fromLegacyPerson p) (officeId o) t
theorem office_fact_compatibility (m : FactualModel) (p : CanonLaw.Person)
    (o : CanonLaw.Office) (t : Instant) :
    holdsLegacyOffice m p o t ↔ m.officeHeld (fromLegacyPerson p) (officeId o) t := Iff.rfl

def major (a : Age) : Prop := CanonLaw.BookI.Preliminary.isMajor a.completedYears
def minor (a : Age) : Prop := CanonLaw.BookI.Preliminary.isMinor a.completedYears
def infant (a : Age) : Prop := CanonLaw.BookI.Preliminary.isInfant a.completedYears
theorem major_iff_legacy (a : Age) :
    major a ↔ CanonLaw.BookI.Preliminary.isMajor a.completedYears := Iff.rfl
theorem major_iff_not_minor (a : Age) : major a ↔ ¬ minor a :=
  CanonLaw.BookI.Preliminary.major_iff_not_minor a.completedYears
theorem status_adult_compatible (a : Age) (lackReason : Bool) :
    (CanonLaw.Review.Foundations.statusOf a.completedYears lackReason).adult =
      decide (18 ≤ a.completedYears) := by rfl
theorem status_infant_compatible (a : Age) (lackReason : Bool) :
    (CanonLaw.Review.Foundations.statusOf a.completedYears lackReason).actualInfant =
      decide (a.completedYears < 7) := by rfl
theorem infant_iff_under_seven (a : Age) : infant a ↔ a.completedYears < 7 := by
  unfold infant CanonLaw.BookI.Preliminary.isInfant CanonLaw.BookI.Preliminary.isMinor
  constructor
  · exact And.right
  · intro h
    exact ⟨Nat.lt_trans h (by decide : 7 < 18), h⟩

/-- The degree arithmetic is the existing kinship measure; the line is supplied. -/
def kinshipMeasure (line : CanonLaw.BookI.Kinship.Line PhysicalPersonId) :
    CanonLaw.BookI.Kinship.LineKind × Nat := CanonLaw.BookI.Kinship.measure line
theorem kinship_measure_compatible (line : CanonLaw.BookI.Kinship.Line PhysicalPersonId) :
    kinshipMeasure line = CanonLaw.BookI.Kinship.measure line := rfl

/-- Degree alone cannot recover line kind. The equivalence requires a supplied
    correspondence between the model's coarse relation and the genealogy. -/
theorem blood_degree_conditional (m : FactualModel) (a b : PhysicalPersonId)
    (line : CanonLaw.BookI.Kinship.LineKind) (degree : Nat)
    (Blood : PhysicalPersonId → PhysicalPersonId → CanonLaw.BookI.Kinship.LineKind → Nat → Prop)
    (correspondence : ∀ x y, Blood x y line degree ↔ m.relatedByBlood x y degree) :
    Blood a b line degree ↔ m.relatedByBlood a b degree := correspondence a b

/-- Marriage at a selected instant and degree-only blood facts recover the
    existing affinity formula only for a supplied line kind and time. -/
theorem affinity_conditional (m : FactualModel) (t : Instant)
    (a b : PhysicalPersonId) (line : CanonLaw.BookI.Kinship.LineKind) (degree : Nat) :
    CanonLaw.BookI.Kinship.affinity (fun x y => m.marriedAt x y t)
      (fun x y _ d => m.relatedByBlood x y d) a b line degree ↔
      ∃ spouse, (m.marriedAt a spouse t ∨ m.marriedAt spouse a t) ∧
        m.relatedByBlood spouse b degree := Iff.rfl

def evidenceValue : CanonLaw.LocalJudgments.Evidence → Option Bool
  | .establishedTrue => some true
  | .establishedFalse => some false
  | .unknown => none
def valueEvidence : Option Bool → CanonLaw.LocalJudgments.Evidence
  | some true => .establishedTrue
  | some false => .establishedFalse
  | none => .unknown
theorem evidence_roundtrip (e : CanonLaw.LocalJudgments.Evidence) :
    valueEvidence (evidenceValue e) = e := by cases e <;> rfl
theorem evidence_unknown_preserved :
    evidenceValue .unknown = none := rfl
theorem evidence_unknown_not_false :
    evidenceValue .unknown ≠ some false := by decide
theorem evidence_value_roundtrip (v : Option Bool) :
    evidenceValue (valueEvidence v) = v := by cases v with
  | none => rfl
  | some b => cases b <;> rfl

theorem local_negation_preserves_unknown :
    evidenceValue (CanonLaw.LocalJudgments.negate .unknown) = none := rfl

/-- Canon 4 protection is reused as an adjudicated local proposition. Its
    `Facts` fields are not reconstructed from raw support or refutation. -/
def canon4Protected (reading : CanonLaw.BookI.Canon4.Reading)
    (facts : CanonLaw.BookI.Canon4.Facts) : Prop :=
  CanonLaw.BookI.Canon4.isProtected reading facts
theorem canon4_protection_compatible (reading : CanonLaw.BookI.Canon4.Reading)
    (facts : CanonLaw.BookI.Canon4.Facts) :
    canon4Protected reading facts ↔ CanonLaw.BookI.Canon4.isProtected reading facts := Iff.rfl

def legacyCanonRef (p : ProvisionId) : CanonLaw.CanonRef :=
  ⟨p.canon.number, p.paragraph, p.item⟩
theorem canon_ref_roundtrip (code : CodeId) (r : CanonLaw.CanonRef) :
    legacyCanonRef (fromLegacyCanon code r) = r := by cases r; rfl
theorem provision_roundtrip (p : ProvisionId) :
    fromLegacyCanon p.canon.code (legacyCanonRef p) = p := by
  cases p with | mk c paragraph item => cases c; rfl
theorem canon_ref_injective (code : CodeId) : Function.Injective (fromLegacyCanon code) := by
  intro a b h
  calc
    a = legacyCanonRef (fromLegacyCanon code a) := (canon_ref_roundtrip code a).symm
    _ = legacyCanonRef (fromLegacyCanon code b) := congrArg legacyCanonRef h
    _ = b := canon_ref_roundtrip code b

/-- Version identity can be projected to the recorded key; the old provision
    string and effective day have no canonical inverse here. -/
def recordedVersionKey (v : CanonLaw.Versions.Version) : String := v.key
def versionWithRecordedKey (p : ProvisionId) (v : CanonLaw.Versions.Version) : VersionId :=
  ⟨p, recordedVersionKey v⟩
theorem version_key_compatible (p : ProvisionId) (v : CanonLaw.Versions.Version) :
    (versionWithRecordedKey p v).key = v.key := rfl

end CanonLaw.Ontology.FoundationAdapters
