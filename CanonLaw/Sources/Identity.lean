import CanonLaw.Core.Identity

namespace CanonLaw.Ontology
structure CodeId where key : String deriving Repr, DecidableEq
structure InstrumentId where key : String deriving Repr, DecidableEq
structure CanonId where
  code : CodeId
  number : Nat
  deriving Repr, DecidableEq
structure ProvisionId where
  canon : CanonId
  paragraph : Option Nat
  item : Option Nat
  deriving Repr, DecidableEq
structure VersionId where
  provision : ProvisionId
  key : String
  deriving Repr, DecidableEq
structure WitnessId where
  version : VersionId
  key : String
  deriving Repr, DecidableEq
def fromLegacyCanon (code : CodeId) (r : CanonLaw.CanonRef) : ProvisionId := ⟨⟨code, r.canon⟩, r.paragraph, r.item⟩
end CanonLaw.Ontology
