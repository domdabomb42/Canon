import CanonLaw.Core.Coherence

/-! Local witness scope: CIC 1983 cc.111–112, 197–199. Rite practice and
Church ascription are distinct; civil prescription rules are not imported. -/
namespace CanonLaw.Stage4.AscriptionPrescription

open CanonLaw.Ontology

structure ChurchId where key : String deriving Repr, DecidableEq

structure BaptismAscription where
  person : PhysicalPersonId
  event : Event
  model : CoherentFacts
  occurred : eventCoherent model event
  fatherChurch : ChurchId
  motherChurch : ChurchId
  chosenChurch : Option ChurchId
  parentalAgreement : Prop
  ageAtBaptism : Option Age
  ageMatches : model.ageAt person event.occurredAt = ageAtBaptism

def adolescentChoiceGround (c : BaptismAscription) : Prop :=
  ∃ a church, c.ageAtBaptism = some a ∧ 14 ≤ a.completedYears ∧
    c.chosenChurch = some church

def parentalChoiceGround (c : BaptismAscription) : Prop :=
  c.parentalAgreement ∧ c.chosenChurch.isSome

theorem unknown_age_does_not_establish_adolescent_choice
    (c : BaptismAscription) (h : c.ageAtBaptism = none) :
    ¬ adolescentChoiceGround c := by
  intro choice
  rcases choice with ⟨a, church, ha, _, _⟩
  rw [h] at ha
  cases ha

/-- c.112 §2: another rite's sacramental practice is not an ascription route. -/
structure TransferCase where
  permissionApostolicSee : Prop
  spouseDeclaration : Prop
  eligibleChildTransfer : Prop
  practicedOtherRite : Prop

def transferGround (c : TransferCase) : Prop :=
  c.permissionApostolicSee ∨ c.spouseDeclaration ∨ c.eligibleChildTransfer

theorem rite_practice_alone_not_transfer :
    ∃ c : TransferCase, c.practicedOtherRite ∧ ¬ transferGround c := by
  exact ⟨⟨False, False, False, True⟩, trivial, by simp [transferGround]⟩

inductive ExcludedSubject where
  | divineLaw | apostolicPrivilegeOnly | spiritualLife
  | certainTerritorialBoundary | massObligation | sacredOrderOffice
  | visitationAndObedience
  deriving Repr, DecidableEq

structure PrescriptionCase where
  interval : Interval
  goodFaith : Instant → Prop
  subjectExcluded : Option ExcludedSubject
  civilRuleSatisfied : Prop

def continuousGoodFaith (c : PrescriptionCase) : Prop :=
  ∀ t, c.interval.start.tick ≤ t.tick → t.tick ≤ c.interval.finish.tick → c.goodFaith t

def prescriptionGround (c : PrescriptionCase) : Prop :=
  c.subjectExcluded = none ∧ c.civilRuleSatisfied ∧ continuousGoodFaith c

theorem excluded_subject_blocks (c : PrescriptionCase) (s : ExcludedSubject)
    (h : c.subjectExcluded = some s) : ¬ prescriptionGround c := by
  intro ground
  unfold prescriptionGround at ground
  rw [h] at ground
  cases ground.1

theorem good_faith_required_throughout (c : PrescriptionCase)
    (h : prescriptionGround c) (t : Instant)
    (afterStart : c.interval.start.tick ≤ t.tick)
    (beforeEnd : t.tick ≤ c.interval.finish.tick) : c.goodFaith t :=
  h.2.2 t afterStart beforeEnd

end CanonLaw.Stage4.AscriptionPrescription
