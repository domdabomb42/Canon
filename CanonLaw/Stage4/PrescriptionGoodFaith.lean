import CanonLaw.Stage4.PrescriptionSubjects

/-! C.198, local witness in
`data/processed/reconciled-candidate-inventory.json`. Good faith is
required at every instant of the identified prescription interval. The
c.1362 proviso is an explicit scoped exception interface; this module does
not state its content or infer validity from that exception. -/
namespace CanonLaw.Stage4.PrescriptionGoodFaith

open CanonLaw.Ontology
open CanonLaw.Stage4.PrescriptionSubjects

structure GoodFaithCase where
  prescription : PrescriptionSubjectCase
  effect : CivilEffect
  goodFaithAt : SubjectId → PrescriptionObject → Instant → Prop
  validPrescription : SubjectId → PrescriptionObject → CivilEffect → Prop
  canon1362Version : VersionId
  withinCanon1362Proviso : VersionId → PrescriptionObject → CivilEffect → Prop

def GoodFaithThroughoutByCanon198 (c : GoodFaithCase) : Prop :=
  ∀ t, c.prescription.interval.start.tick ≤ t.tick →
    t.tick ≤ c.prescription.interval.finish.tick →
    c.goodFaithAt c.prescription.claimant c.prescription.object t

def CompliesWithCanon198 (c : GoodFaithCase) : Prop :=
  ¬ c.withinCanon1362Proviso c.canon1362Version
    c.prescription.object c.effect →
  c.validPrescription c.prescription.claimant
    c.prescription.object c.effect →
  GoodFaithThroughoutByCanon198 c

theorem one_bad_faith_instant_defeats_ordinary_validity
    (c : GoodFaithCase)
    (compliant : CompliesWithCanon198 c)
    (notExcepted : ¬ c.withinCanon1362Proviso c.canon1362Version
      c.prescription.object c.effect)
    (t : Instant)
    (afterStart : c.prescription.interval.start.tick ≤ t.tick)
    (beforeEnd : t.tick ≤ c.prescription.interval.finish.tick)
    (badFaith : ¬ c.goodFaithAt c.prescription.claimant
      c.prescription.object t) :
    ¬ c.validPrescription c.prescription.claimant
      c.prescription.object c.effect := by
  intro valid
  exact badFaith ((compliant notExcepted valid) t afterStart beforeEnd)

theorem good_faith_only_at_start_is_insufficient
    (c : GoodFaithCase) (later : Instant)
    (_atStart : c.goodFaithAt c.prescription.claimant
      c.prescription.object c.prescription.interval.start)
    (inside : c.prescription.interval.start.tick ≤ later.tick ∧
      later.tick ≤ c.prescription.interval.finish.tick)
    (laterBad : ¬ c.goodFaithAt c.prescription.claimant
      c.prescription.object later) :
    ¬ GoodFaithThroughoutByCanon198 c := by
  intro throughout
  exact laterBad (throughout later inside.1 inside.2)

end CanonLaw.Stage4.PrescriptionGoodFaith
