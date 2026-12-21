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

def GoodFaithThroughoutByCanon198 (c : GoodFaithCase) : Prop :=
  ∀ t, c.prescription.interval.start.tick ≤ t.tick →
    t.tick ≤ c.prescription.interval.finish.tick →
    c.goodFaithAt c.prescription.claimant c.prescription.object t

def CompliesWithCanon198 (c : GoodFaithCase) : Prop :=
  GoodFaithThroughoutByCanon198 c

/-- These positive source requirements are not a certification of all
possible civil or canonical conditions in an individual matter. -/
def OrdinaryPrescriptionPrerequisitesByCanon198 (c : GoodFaithCase) : Prop :=
  CivilRequirementsForReceivedPrescriptionByCanon197 c.prescription c.effect ∧
  CompliesWithCanon198 c

/-- C.1362 reserves prescription of criminal action. It is not a general
exception for an ordinary subjective right or civil obligation. Specific
penal rules and their temporal application remain independent evidence. -/
structure Canon1362CriminalActionPrescriptionCase where
  criminalAction : ActId
  delict : ActId
  accused : PhysicalPersonId
  requiredPeriod : Interval
  ruleVersion : VersionId
  applicableCanon1362 : VersionId → ActId → ActId → PhysicalPersonId → Interval → Prop
  penalPrescriptionRequirementsMet : VersionId → ActId → ActId → PhysicalPersonId → Interval → Prop

def ReservedCanon1362PrescriptionByCanon198 (c : Canon1362CriminalActionPrescriptionCase) : Prop :=
  c.applicableCanon1362 c.ruleVersion c.criminalAction c.delict c.accused c.requiredPeriod ∧
  c.penalPrescriptionRequirementsMet c.ruleVersion c.criminalAction c.delict c.accused c.requiredPeriod

theorem one_bad_faith_instant_defeats_ordinary_validity
    (c : GoodFaithCase) (t : Instant)
    (afterStart : c.prescription.interval.start.tick ≤ t.tick)
    (beforeEnd : t.tick ≤ c.prescription.interval.finish.tick)
    (badFaith : ¬ c.goodFaithAt c.prescription.claimant c.prescription.object t) :
    ¬ OrdinaryPrescriptionPrerequisitesByCanon198 c := by
  intro valid
  exact badFaith (valid.2 t afterStart beforeEnd)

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
