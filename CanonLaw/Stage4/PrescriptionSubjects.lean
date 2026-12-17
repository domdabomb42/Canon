import CanonLaw.Stage4.AscriptionPrescription
import CanonLaw.Sources.Identity

/-! Cc.197–199, local witness in
`data/processed/reconciled-candidate-inventory.json`. A civil rule of an
identified nation is an external input. The seven exclusion classes are
attached to a typed subject rather than an unrelated Boolean flag. -/
namespace CanonLaw.Stage4.PrescriptionSubjects

open CanonLaw.Ontology

structure NationId where key : String deriving DecidableEq, Repr
structure RightId where key : String deriving DecidableEq, Repr
structure ObligationId where key : String deriving DecidableEq, Repr

inductive PrescriptionObject where
  | subjectiveRight (id : RightId)
  | obligation (id : ObligationId)
  | territorialBoundary (a b : TerritoryId)
  | massOffering (id : ObligationId)
  | officeProvision (office : OfficeId)
  | visitationRight (id : RightId)
  | obedienceDuty (id : ObligationId)
  deriving DecidableEq

inductive CivilEffect where
  | acquireRight | loseRight | releasedFromObligation
  deriving DecidableEq

structure PrescriptionSubjectCase where
  object : PrescriptionObject
  nation : NationId
  interval : Interval
  claimant : SubjectId
  civilRuleFor : NationId → PrescriptionObject → CivilEffect →
    Interval → SubjectId → Prop
  canonicalException : VersionId → PrescriptionObject → Prop
  exceptionSurveyComplete : Prop
  divineNatural : PrescriptionObject → Prop
  divinePositive : PrescriptionObject → Prop
  apostolicPrivilegeOnly : RightId → Prop
  directlySpiritualLife : PrescriptionObject → Prop
  certainAndUndoubted : TerritoryId → TerritoryId → Prop
  massOfferingOrObligation : ObligationId → Prop
  sacredOrderRequired : OfficeId → Prop
  visitationOrObedienceWouldEliminateAllAuthority :
    PrescriptionObject → Prop

inductive ExcludedByCanon199 (c : PrescriptionSubjectCase) : Prop where
  | divineNatural : c.divineNatural c.object → ExcludedByCanon199 c
  | divinePositive : c.divinePositive c.object → ExcludedByCanon199 c
  | apostolicPrivilege (right : RightId) :
      c.object = .subjectiveRight right →
      c.apostolicPrivilegeOnly right → ExcludedByCanon199 c
  | spiritualLife : c.directlySpiritualLife c.object → ExcludedByCanon199 c
  | territorialBoundary (a b : TerritoryId) :
      c.object = .territorialBoundary a b →
      c.certainAndUndoubted a b → ExcludedByCanon199 c
  | massOffering (id : ObligationId) :
      c.object = .massOffering id →
      c.massOfferingOrObligation id → ExcludedByCanon199 c
  | sacredOrderOffice (office : OfficeId) :
      c.object = .officeProvision office →
      c.sacredOrderRequired office → ExcludedByCanon199 c
  | visitation (right : RightId) :
      c.object = .visitationRight right →
      c.visitationOrObedienceWouldEliminateAllAuthority c.object →
      ExcludedByCanon199 c
  | obedience (duty : ObligationId) :
      c.object = .obedienceDuty duty →
      c.visitationOrObedienceWouldEliminateAllAuthority c.object →
      ExcludedByCanon199 c

/-- The ordinary c.197 route receives the identified nation's civil rule
only when no surveyed canonical exception or c.199 exclusion applies. -/
def ReceivesCivilPrescriptionByCanon197
    (c : PrescriptionSubjectCase) (effect : CivilEffect) : Prop :=
  c.civilRuleFor c.nation c.object effect c.interval c.claimant ∧
  c.exceptionSurveyComplete ∧
  (∀ version : VersionId, ¬ c.canonicalException version c.object) ∧
  ¬ ExcludedByCanon199 c ∧
  (match c.object, effect with
   | .subjectiveRight _, .acquireRight => True
   | .subjectiveRight _, .loseRight => True
   | .obligation _, .releasedFromObligation => True
   | _, _ => False)

theorem unsurveyed_exceptions_do_not_establish_canon197_route
    (c : PrescriptionSubjectCase) (effect : CivilEffect)
    (unsurveyed : ¬ c.exceptionSurveyComplete) :
    ¬ ReceivesCivilPrescriptionByCanon197 c effect := by
  intro route
  exact unsurveyed route.2.1

theorem identified_canonical_exception_blocks_civil_reception
    (c : PrescriptionSubjectCase) (effect : CivilEffect)
    (version : VersionId)
    (excepted : c.canonicalException version c.object) :
    ¬ ReceivesCivilPrescriptionByCanon197 c effect := by
  intro route
  exact route.2.2.1 version excepted

theorem c199_exclusion_blocks_civil_prescription
    (c : PrescriptionSubjectCase) (effect : CivilEffect)
    (excluded : ExcludedByCanon199 c) :
    ¬ ReceivesCivilPrescriptionByCanon197 c effect := by
  intro route
  exact route.2.2.2.1 excluded

theorem obligation_cannot_be_acquired_as_a_right
    (c : PrescriptionSubjectCase) (id : ObligationId)
    (object : c.object = .obligation id) :
    ¬ ReceivesCivilPrescriptionByCanon197 c .acquireRight := by
  intro route
  have shape := route.2.2.2.2
  simp [object] at shape

theorem divine_law_excludes_identified_subject
    (c : PrescriptionSubjectCase)
    (divine : c.divineNatural c.object ∨ c.divinePositive c.object) :
    ExcludedByCanon199 c := by
  rcases divine with natural | positive
  · exact .divineNatural natural
  · exact .divinePositive positive

theorem apostolic_privilege_exclusion_requires_identified_right
    (c : PrescriptionSubjectCase) (right : RightId)
    (object : c.object = .subjectiveRight right)
    (only : c.apostolicPrivilegeOnly right) :
    ExcludedByCanon199 c := .apostolicPrivilege right object only

theorem spiritual_life_excludes_identified_subject
    (c : PrescriptionSubjectCase)
    (spiritual : c.directlySpiritualLife c.object) :
    ExcludedByCanon199 c := .spiritualLife spiritual

theorem certain_boundary_excludes_prescription
    (c : PrescriptionSubjectCase) (a b : TerritoryId)
    (object : c.object = .territorialBoundary a b)
    (certain : c.certainAndUndoubted a b) :
    ExcludedByCanon199 c := .territorialBoundary a b object certain

theorem mass_offering_excludes_prescription
    (c : PrescriptionSubjectCase) (id : ObligationId)
    (object : c.object = .massOffering id)
    (mass : c.massOfferingOrObligation id) :
    ExcludedByCanon199 c := .massOffering id object mass

theorem sacred_order_office_excludes_prescription
    (c : PrescriptionSubjectCase) (office : OfficeId)
    (object : c.object = .officeProvision office)
    (requires : c.sacredOrderRequired office) :
    ExcludedByCanon199 c := .sacredOrderOffice office object requires

theorem visitation_or_obedience_excludes_total_loss_of_authority
    (c : PrescriptionSubjectCase)
    (shape : (∃ right, c.object = .visitationRight right) ∨
      (∃ duty, c.object = .obedienceDuty duty))
    (eliminates : c.visitationOrObedienceWouldEliminateAllAuthority c.object) :
    ExcludedByCanon199 c := by
  rcases shape with ⟨right, eq⟩ | ⟨duty, eq⟩
  · exact .visitation right eq eliminates
  · exact .obedience duty eq eliminates

end CanonLaw.Stage4.PrescriptionSubjects
