import CanonLaw.Core.Acts

set_option autoImplicit false

namespace CanonLaw.LocalQwen

open CanonLaw.Ontology

/- A local model of the identified c.437 §3 Latin witness. The case facts,
   including see identity and occurrence, must be supplied independently. -/
structure Canon437_p3_MetropolitanSeeId where
  key : String
  deriving Repr, DecidableEq

structure Canon437_p3_TransferCase where
  person : PhysicalPersonId
  event : EventId
  fromSee : Canon437_p3_MetropolitanSeeId
  toSee : Canon437_p3_MetropolitanSeeId
  occurredAt : Instant
  differentSee : fromSee ≠ toSee

structure Canon437_p3_Facts where
  metropolitanAtOrigin : PhysicalPersonId → Canon437_p3_MetropolitanSeeId → EventId → Prop
  transferOccurred : EventId → PhysicalPersonId → Canon437_p3_MetropolitanSeeId → Canon437_p3_MetropolitanSeeId → Instant → Prop
  needsNewPalliumForSee : PhysicalPersonId → Canon437_p3_MetropolitanSeeId → Instant → Prop

/-- "Metropolita, si ad aliam sedem metropolitanam transferatur, novo indiget pallio."
    This defines a one-way source-scoped proposition; it does not assert it. -/
def Canon437_p3_NewPalliumAfterTransfer (f : Canon437_p3_Facts) : Prop :=
  ∀ c : Canon437_p3_TransferCase,
    f.metropolitanAtOrigin c.person c.fromSee c.event →
    f.transferOccurred c.event c.person c.fromSee c.toSee c.occurredAt →
    f.needsNewPalliumForSee c.person c.toSee c.occurredAt

/-- A logical instantiation of the supplied rule and supplied case facts. -/
theorem Canon437_p3_apply
    (f : Canon437_p3_Facts) (c : Canon437_p3_TransferCase)
    (rule : Canon437_p3_NewPalliumAfterTransfer f)
    (office : f.metropolitanAtOrigin c.person c.fromSee c.event)
    (transfer : f.transferOccurred c.event c.person c.fromSee c.toSee c.occurredAt) :
    f.needsNewPalliumForSee c.person c.toSee c.occurredAt :=
  rule c office transfer

end CanonLaw.LocalQwen
