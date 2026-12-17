import CanonLaw.Core.Subjects

namespace CanonLaw.Ontology
structure EventId where key : String deriving Repr, DecidableEq
structure ActId where key : String deriving Repr, DecidableEq
inductive ParticipantRole where | actor | recipient | witness | assistant deriving Repr, DecidableEq
structure Event where
  id : EventId
  occurredAt : Instant
structure Act where
  id : ActId
  event : EventId
structure ActCircumstance where
  act : ActId
  label : String
end CanonLaw.Ontology
