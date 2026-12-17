import CanonLaw.Core.Acts

namespace CanonLaw.Ontology
/-- Supplied case facts; fields are independent and carry no legal judgment. -/
structure FactualModel where
  memberOf : SubjectId → InstitutionId → Instant → Prop
  hasStatus : PhysicalPersonId → StatusKind → Instant → Prop
  officeHeld : PhysicalPersonId → OfficeId → Instant → Prop
  ordainedAt : PhysicalPersonId → Instant → Prop
  delegatedBy : SubjectId → SubjectId → JurisdictionId → Instant → Prop
  residesIn : SubjectId → TerritoryId → Instant → Prop
  relatedByBlood : PhysicalPersonId → PhysicalPersonId → Nat → Prop
  marriedAt : PhysicalPersonId → PhysicalPersonId → Instant → Prop
  participant : ActId → SubjectId → ParticipantRole → Prop
  eventOccurred : EventId → Instant → Prop
end CanonLaw.Ontology
