import CanonLaw.Core.Time

namespace CanonLaw.Ontology
inductive StatusKind where | baptized | cleric | religious | lay deriving Repr, DecidableEq
structure Scope where
  territory : Option TerritoryId := none
  institution : Option InstitutionId := none
  subject : Option SubjectId := none
  deriving Repr
end CanonLaw.Ontology
