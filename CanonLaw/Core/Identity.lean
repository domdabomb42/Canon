import CanonLaw.Core.Types

namespace CanonLaw.Ontology
structure PhysicalPersonId where key : String deriving Repr, DecidableEq
structure JuridicPersonId where key : String deriving Repr, DecidableEq
inductive SubjectId where
  | physical : PhysicalPersonId → SubjectId
  | juridic : JuridicPersonId → SubjectId
  deriving Repr, DecidableEq
structure InstitutionId where key : String deriving Repr, DecidableEq
structure OfficeId where key : String deriving Repr, DecidableEq
structure TerritoryId where key : String deriving Repr, DecidableEq
structure JurisdictionId where key : String deriving Repr, DecidableEq

def fromLegacyPerson (p : CanonLaw.Person) : PhysicalPersonId := ⟨p.key⟩
def toLegacyPerson (p : PhysicalPersonId) : CanonLaw.Person := ⟨p.key⟩
theorem legacy_person_roundtrip (p : CanonLaw.Person) : toLegacyPerson (fromLegacyPerson p) = p := by cases p; rfl
theorem new_person_roundtrip (p : PhysicalPersonId) : fromLegacyPerson (toLegacyPerson p) = p := by cases p; rfl
theorem subject_kinds_disjoint (p : PhysicalPersonId) (j : JuridicPersonId) : SubjectId.physical p ≠ SubjectId.juridic j := by intro h; cases h
end CanonLaw.Ontology
