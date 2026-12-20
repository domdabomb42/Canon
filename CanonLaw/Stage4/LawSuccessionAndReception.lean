import CanonLaw.Stage4.LawPromulgationAndForce

/-! Cc.20–22, local witnesses in
`data/processed/reconciled-candidate-inventory.json`. Later law identity,
express statement, direct conflict, comprehensive reordering, protected
particular or special law, doubtful revocation, and reception of a civil
effect are separate. Factual force and legislative applicability remain
external source-specific premises. -/
namespace CanonLaw.Stage4.LawSuccessionAndReception

open CanonLaw.Ontology
open CanonLaw.Stage4.LawPromulgationAndForce

inductive DisplacementKind where | abrogation | derogation
  deriving DecidableEq

inductive ParticularProtectionReading where
  | allDisplacement
  | derogationOnly
  deriving DecidableEq

structure LawSuccessionCase where
  earlier : VersionId
  later : VersionId
  earlierPromulgated : Instant
  laterPromulgated : Instant
  chronological : earlierPromulgated.tick < laterPromulgated.tick
  operativeAt : Instant
  currentlyEffective : VersionId → Instant → Prop
  protectionReading : ParticularProtectionReading
  laterReach : LawReach
  earlierParticular : VersionId → Prop
  earlierSpecial : VersionId → Prop
  expresslyDisplaces : VersionId → VersionId → DisplacementKind → Prop
  directlyContrary : VersionId → VersionId → Prop
  completelyReorders : VersionId → VersionId → Prop
  expresslyTouchesProtectedLaw : VersionId → VersionId → Prop
  affectedExtent : DisplacementKind

def ProtectedEarlierLawByCanon20 (c : LawSuccessionCase) : Prop :=
  c.laterReach = .universal ∧
  (c.earlierParticular c.earlier ∨ c.earlierSpecial c.earlier) ∧
  ¬ c.expresslyTouchesProtectedLaw c.later c.earlier ∧
  ¬ c.expresslyDisplaces c.later c.earlier c.affectedExtent ∧
  (c.protectionReading = .allDisplacement ∨ c.affectedExtent = .derogation)

inductive DisplacementGroundByCanon20
    (c : LawSuccessionCase) : Prop where
  | express : c.expresslyDisplaces c.later c.earlier c.affectedExtent →
      DisplacementGroundByCanon20 c
  | direct : c.directlyContrary c.later c.earlier →
      DisplacementGroundByCanon20 c
  | reordered : c.completelyReorders c.later c.earlier →
      DisplacementGroundByCanon20 c

def DisplacedByCanon20 (c : LawSuccessionCase) : Prop :=
  DisplacementGroundByCanon20 c ∧
  ¬ ProtectedEarlierLawByCanon20 c ∧
  c.currentlyEffective c.later c.operativeAt ∧
  c.laterPromulgated.tick ≤ c.operativeAt.tick

theorem later_universal_law_does_not_displace_unmentioned_particular_law
    (c : LawSuccessionCase)
    (universal : c.laterReach = .universal)
    (particular : c.earlierParticular c.earlier)
    (unmentioned : ¬ c.expresslyTouchesProtectedLaw c.later c.earlier)
    (noExpress : ¬ c.expresslyDisplaces c.later c.earlier c.affectedExtent)
    (scope : c.protectionReading = .allDisplacement ∨ c.affectedExtent = .derogation) :
    ¬ DisplacedByCanon20 c := by
  intro displacement
  exact displacement.2.1 ⟨universal, Or.inl particular, unmentioned, noExpress, scope⟩

/-- A later law explicitly displacing the earlier one is itself an express
    provision, regardless of whether a separate summary flag records it. -/
theorem express_displacement_defeats_protection
    (c : LawSuccessionCase)
    (express : c.expresslyDisplaces c.later c.earlier c.affectedExtent)
    (effective : c.currentlyEffective c.later c.operativeAt)
    (ordered : c.laterPromulgated.tick ≤ c.operativeAt.tick) :
    DisplacedByCanon20 c :=
  ⟨.express express, (fun protection => protection.2.2.2.1 express), effective, ordered⟩

theorem direct_contrariety_is_a_displacement_ground
    (c : LawSuccessionCase)
    (contrary : c.directlyContrary c.later c.earlier) :
    DisplacementGroundByCanon20 c := .direct contrary

structure RevocationDoubtCase where
  earlier : VersionId
  later : VersionId
  doubtfulRevocation : VersionId → VersionId → Prop
  relatesTexts : VersionId → VersionId → Prop
  harmonizable : VersionId → VersionId → Prop
  harmonized : VersionId → VersionId → Prop

def HarmonizationDutyByCanon21 (c : RevocationDoubtCase) : Prop :=
  c.doubtfulRevocation c.later c.earlier →
    c.relatesTexts c.later c.earlier ∧
    (c.harmonizable c.later c.earlier →
      c.harmonized c.later c.earlier)

/-- An evidentiary disposition in doubt, not a decision certifying that
    the prior law remains in force. -/
inductive DoubtDisposition where | doNotPresumeRevoked | presumeRevoked
  deriving DecidableEq

inductive DispositionByCanon21 (c : RevocationDoubtCase) :
    DoubtDisposition → Prop where
  | noPresumption : c.doubtfulRevocation c.later c.earlier →
      DispositionByCanon21 c .doNotPresumeRevoked

/-- An independently supplied decision must avoid presuming revocation
    where there is doubt; outside doubt this proposition imposes no decision. -/
def DispositionCompliesByCanon21 (c : RevocationDoubtCase)
    (decision : DoubtDisposition) : Prop :=
  c.doubtfulRevocation c.later c.earlier → decision ≠ .presumeRevoked

theorem presuming_revocation_in_doubt_violates_canon21
    (c : RevocationDoubtCase)
    (doubt : c.doubtfulRevocation c.later c.earlier) :
    ¬ DispositionCompliesByCanon21 c .presumeRevoked :=
  fun compliance => compliance doubt rfl

theorem doubtful_revocation_cannot_be_presumed
    (c : RevocationDoubtCase) :
    ¬ DispositionByCanon21 c .presumeRevoked := by
  intro disposition
  cases disposition

theorem harmonizable_doubt_requires_harmonized_reading
    (c : RevocationDoubtCase)
    (doubt : c.doubtfulRevocation c.later c.earlier)
    (possible : c.harmonizable c.later c.earlier)
    (duty : HarmonizationDutyByCanon21 c) :
    c.harmonized c.later c.earlier :=
  (duty doubt).2 possible

structure CivilEffectId where key : String deriving DecidableEq, Repr

structure CivilReceptionCase where
  canonLaw : VersionId
  civilLaw : String
  matter : String
  yieldsTo : VersionId → String → String → Prop
  civilEffect : String → String → CivilEffectId → Prop
  contraryToDivineLaw : String → String → CivilEffectId → Prop
  contraryCanonicalProvision : Option VersionId
  canonProvidesOtherwise : VersionId → String → CivilEffectId → Prop
  canonicalExceptionSurveyComplete : Prop

def SameEffectInCanonLawByCanon22
    (c : CivilReceptionCase) (effect : CivilEffectId) : Prop :=
  c.yieldsTo c.canonLaw c.civilLaw c.matter ∧
  c.civilEffect c.civilLaw c.matter effect ∧
  ¬ c.contraryToDivineLaw c.civilLaw c.matter effect ∧
  c.canonicalExceptionSurveyComplete ∧
  (∀ exception, ¬ c.canonProvidesOtherwise exception c.matter effect)

theorem civil_effect_conflicting_with_divine_law_is_not_received
    (c : CivilReceptionCase) (effect : CivilEffectId)
    (contrary : c.contraryToDivineLaw c.civilLaw c.matter effect) :
    ¬ SameEffectInCanonLawByCanon22 c effect :=
  fun received => received.2.2.1 contrary

theorem identified_canonical_exception_blocks_civil_effect
    (c : CivilReceptionCase) (effect : CivilEffectId)
    (exception : VersionId)
    (_selected : c.contraryCanonicalProvision = some exception)
    (otherwise : c.canonProvidesOtherwise exception c.matter effect) :
    ¬ SameEffectInCanonLawByCanon22 c effect :=
  fun received => received.2.2.2.2 exception otherwise

theorem any_canonical_exception_blocks_civil_effect
    (c : CivilReceptionCase) (effect : CivilEffectId)
    (exception : VersionId)
    (otherwise : c.canonProvidesOtherwise exception c.matter effect) :
    ¬ SameEffectInCanonLawByCanon22 c effect :=
  fun received => received.2.2.2.2 exception otherwise

theorem received_effect_requires_same_referred_matter
    (c : CivilReceptionCase) (effect : CivilEffectId)
    (received : SameEffectInCanonLawByCanon22 c effect) :
    c.civilEffect c.civilLaw c.matter effect := received.2.1

end CanonLaw.Stage4.LawSuccessionAndReception
