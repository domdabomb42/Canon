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
structure BoundaryId where key : String deriving DecidableEq, Repr
structure MassOfferingId where key : String deriving DecidableEq, Repr

inductive PrescriptionObject where
  | subjectiveRight (id : RightId)
  | obligation (id : ObligationId)
  | territorialBoundary (boundary : BoundaryId) (a b : TerritoryId)
  | massOffering (id : MassOfferingId)
  | massObligation (id : ObligationId)
  | officeProvision (office : OfficeId)
  | visitationRight (id : RightId)
  | obedienceDuty (id : ObligationId)
  deriving DecidableEq

inductive CivilEffect where
  | acquireRight | loseRight | releasedFromObligation
  deriving DecidableEq

/-- Conditional readings of c.199 n.7: the two consequences are jointly
required, or the corresponding consequence protects each right/duty. No
default reading is selected. -/
inductive VisitationObedienceReading where
  | jointConsequences
  | correspondingConsequence
  deriving Repr, DecidableEq

structure PrescriptionSubjectCase where
  object : PrescriptionObject
  nation : NationId
  interval : Interval
  claimant : SubjectId
  claimedEffect : CivilEffect
  visitationObedienceReading : VisitationObedienceReading
  nationGoverns : NationId → PrescriptionObject → Interval → SubjectId → Prop
  civilRuleFor : VersionId → NationId → PrescriptionObject → CivilEffect →
    Interval → SubjectId → Prop
  civilRequirementsMet : VersionId → NationId → PrescriptionObject → CivilEffect →
    Interval → SubjectId → Prop
  civilEffectConflictsWithDivineLaw : VersionId → NationId → PrescriptionObject → CivilEffect →
    Interval → SubjectId → Prop
  canonicalException : VersionId → PrescriptionObject → CivilEffect → Interval → SubjectId → Prop
  classifiedAsSubjectiveRight : PrescriptionObject → SubjectId → Interval → Prop
  classifiedAsObligation : PrescriptionObject → SubjectId → Interval → Prop
  exceptionSurveyComplete : Prop
  sameLegalPrescriptionObject : PrescriptionObject → PrescriptionObject → SubjectId → Interval → Prop
  divineNatural : PrescriptionObject → Prop
  divinePositive : PrescriptionObject → Prop
  apostolicPrivilegeCanConfer : RightId → Interval → Prop
  otherAcquisitionRouteAvailable : RightId → Interval → Prop
  acquisitionRouteSurveyComplete : RightId → Interval → Prop
  directlyRegardsSpiritualLifeOfFaithful : PrescriptionObject → Interval → Prop
  boundaryOfEcclesiasticalCircumscription : BoundaryId → TerritoryId → TerritoryId → Interval → Prop
  boundaryCertain : BoundaryId → TerritoryId → TerritoryId → Interval → Prop
  boundaryUndoubted : BoundaryId → TerritoryId → TerritoryId → Interval → Prop
  actualMassOffering : MassOfferingId → Interval → Prop
  actualMassObligation : ObligationId → Interval → Prop
  ecclesiasticalOffice : OfficeId → Interval → Prop
  officeProvisionNormApplies : VersionId → OfficeId → Interval → Prop
  sacredOrderExerciseRequiredByLaw : VersionId → OfficeId → Interval → Prop
  affectedFaithfulSurveyComplete : PrescriptionObject -> CivilEffect -> Interval -> Prop
  faithfulAffectedByPrescription : PrescriptionObject → CivilEffect → PhysicalPersonId → Interval → Prop
  ecclesiasticalAuthorityScopeReviewed : PrescriptionObject → CivilEffect → PhysicalPersonId → Interval → Prop
  visitationAuthorityAfterPrescription : PrescriptionObject → CivilEffect → PhysicalPersonId → SubjectId → Interval → Prop
  obedienceAuthorityAfterPrescription : PrescriptionObject → CivilEffect → PhysicalPersonId → SubjectId → Interval → Prop

/-- A right or obligation can be described by both a general identifier
and a more specific subject class. The exclusion follows the established
same legal object, rather than the caller's chosen representation. -/
def IdentifiedPrescriptionObjectByCanon199 (c : PrescriptionSubjectCase)
    (object : PrescriptionObject) : Prop :=
  c.object = object ∨ c.sameLegalPrescriptionObject c.object object c.claimant c.interval

def RightOrObligationByCanon199 (c : PrescriptionSubjectCase) (object : PrescriptionObject) : Prop :=
  match object with
  | .subjectiveRight _ | .obligation _ | .visitationRight _ | .obedienceDuty _ | .massObligation _ => True
  | .massOffering _ => c.classifiedAsSubjectiveRight object c.claimant c.interval ∨ c.classifiedAsObligation object c.claimant c.interval
  | .territorialBoundary _ _ _ | .officeProvision _ =>
      c.classifiedAsSubjectiveRight object c.claimant c.interval

def IdentifiedRightByCanon199 (c : PrescriptionSubjectCase) (right : RightId) : Prop :=
  IdentifiedPrescriptionObjectByCanon199 c (.subjectiveRight right) ∨
  IdentifiedPrescriptionObjectByCanon199 c (.visitationRight right)

def ObtainableOnlyByApostolicPrivilegeByCanon199 (c : PrescriptionSubjectCase) (right : RightId) : Prop :=
  c.apostolicPrivilegeCanConfer right c.interval ∧
  c.acquisitionRouteSurveyComplete right c.interval ∧
  ¬ c.otherAcquisitionRouteAvailable right c.interval

def DirectSpiritualLifeRightOrObligationByCanon199 (c : PrescriptionSubjectCase)
    (object : PrescriptionObject) : Prop :=
  RightOrObligationByCanon199 c object ∧
  c.directlyRegardsSpiritualLifeOfFaithful object c.interval

def CertainEcclesiasticalBoundaryByCanon199 (c : PrescriptionSubjectCase)
    (boundary : BoundaryId) (a b : TerritoryId) : Prop :=
  c.boundaryOfEcclesiasticalCircumscription boundary a b c.interval ∧
  c.boundaryCertain boundary a b c.interval ∧
  c.boundaryUndoubted boundary a b c.interval

def SacredOrderExerciseOfficeByCanon199 (c : PrescriptionSubjectCase) (office : OfficeId) : Prop :=
  c.ecclesiasticalOffice office c.interval ∧
  ∃ law, c.officeProvisionNormApplies law office c.interval ∧
    c.sacredOrderExerciseRequiredByLaw law office c.interval

def NoVisitationAuthorityAfterPrescriptionByCanon199 (c : PrescriptionSubjectCase)
    (object : PrescriptionObject) (person : PhysicalPersonId) : Prop :=
  ∀ authority, ¬ c.visitationAuthorityAfterPrescription object c.claimedEffect person authority c.interval

def NoObedienceAuthorityAfterPrescriptionByCanon199 (c : PrescriptionSubjectCase)
    (object : PrescriptionObject) (person : PhysicalPersonId) : Prop :=
  ∀ authority, ¬ c.obedienceAuthorityAfterPrescription object c.claimedEffect person authority c.interval

def VisitationExclusionByCanon199 (c : PrescriptionSubjectCase) (right : RightId) : Prop :=
  ∃ person, c.faithfulAffectedByPrescription (.visitationRight right) c.claimedEffect person c.interval ∧
    c.ecclesiasticalAuthorityScopeReviewed (.visitationRight right) c.claimedEffect person c.interval ∧
    match c.visitationObedienceReading with
    | .jointConsequences =>
        NoVisitationAuthorityAfterPrescriptionByCanon199 c (.visitationRight right) person ∧
        NoObedienceAuthorityAfterPrescriptionByCanon199 c (.visitationRight right) person
    | .correspondingConsequence =>
        NoVisitationAuthorityAfterPrescriptionByCanon199 c (.visitationRight right) person

def ObedienceExclusionByCanon199 (c : PrescriptionSubjectCase) (duty : ObligationId) : Prop :=
  ∃ person, c.faithfulAffectedByPrescription (.obedienceDuty duty) c.claimedEffect person c.interval ∧
    c.ecclesiasticalAuthorityScopeReviewed (.obedienceDuty duty) c.claimedEffect person c.interval ∧
    match c.visitationObedienceReading with
    | .jointConsequences =>
        NoVisitationAuthorityAfterPrescriptionByCanon199 c (.obedienceDuty duty) person ∧
        NoObedienceAuthorityAfterPrescriptionByCanon199 c (.obedienceDuty duty) person
    | .correspondingConsequence =>
        NoObedienceAuthorityAfterPrescriptionByCanon199 c (.obedienceDuty duty) person

/-- A reception inquiry must actually review the authority consequences
for each affected member and all identified n.7 subjects, including aliases.
A missing population or authority review is unknown, not a clear exception. -/
def VisitationObedienceScopeReviewedByCanon199 (c : PrescriptionSubjectCase) : Prop :=
  (forall right, IdentifiedPrescriptionObjectByCanon199 c (.visitationRight right) ->
    c.affectedFaithfulSurveyComplete (.visitationRight right) c.claimedEffect c.interval ∧
    forall person, c.faithfulAffectedByPrescription (.visitationRight right) c.claimedEffect person c.interval ->
      c.ecclesiasticalAuthorityScopeReviewed (.visitationRight right) c.claimedEffect person c.interval) ∧
  (forall duty, IdentifiedPrescriptionObjectByCanon199 c (.obedienceDuty duty) ->
    c.affectedFaithfulSurveyComplete (.obedienceDuty duty) c.claimedEffect c.interval ∧
    forall person, c.faithfulAffectedByPrescription (.obedienceDuty duty) c.claimedEffect person c.interval ->
      c.ecclesiasticalAuthorityScopeReviewed (.obedienceDuty duty) c.claimedEffect person c.interval)

inductive ExcludedByCanon199 (c : PrescriptionSubjectCase) : Prop where
  | divineNatural (object : PrescriptionObject) : IdentifiedPrescriptionObjectByCanon199 c object → RightOrObligationByCanon199 c object → c.divineNatural object → ExcludedByCanon199 c
  | divinePositive (object : PrescriptionObject) : IdentifiedPrescriptionObjectByCanon199 c object → RightOrObligationByCanon199 c object → c.divinePositive object → ExcludedByCanon199 c
  | apostolicPrivilege (right : RightId) :
      IdentifiedRightByCanon199 c right →
      ObtainableOnlyByApostolicPrivilegeByCanon199 c right → ExcludedByCanon199 c
  | spiritualLife (object : PrescriptionObject) : IdentifiedPrescriptionObjectByCanon199 c object → DirectSpiritualLifeRightOrObligationByCanon199 c object → ExcludedByCanon199 c
  | territorialBoundary (boundary : BoundaryId) (a b : TerritoryId) :
      IdentifiedPrescriptionObjectByCanon199 c (.territorialBoundary boundary a b) →
      CertainEcclesiasticalBoundaryByCanon199 c boundary a b → ExcludedByCanon199 c
  | massOffering (id : MassOfferingId) :
      IdentifiedPrescriptionObjectByCanon199 c (.massOffering id) →
      c.actualMassOffering id c.interval → ExcludedByCanon199 c
  | massObligation (id : ObligationId) :
      IdentifiedPrescriptionObjectByCanon199 c (.massObligation id) →
      c.actualMassObligation id c.interval → ExcludedByCanon199 c
  | sacredOrderOffice (office : OfficeId) :
      IdentifiedPrescriptionObjectByCanon199 c (.officeProvision office) →
      SacredOrderExerciseOfficeByCanon199 c office → ExcludedByCanon199 c
  | visitation (right : RightId) :
      IdentifiedPrescriptionObjectByCanon199 c (.visitationRight right) →
      VisitationExclusionByCanon199 c right →
      ExcludedByCanon199 c
  | obedience (duty : ObligationId) :
      IdentifiedPrescriptionObjectByCanon199 c (.obedienceDuty duty) →
      ObedienceExclusionByCanon199 c duty →
      ExcludedByCanon199 c

/-- Special subject labels record possible canonical exclusions, not
a blanket conclusion that the object has no subjective right or duty. -/
def CivilEffectMatchesObjectByCanon197 (c : PrescriptionSubjectCase) (effect : CivilEffect) : Prop :=
  c.claimedEffect = effect ∧
  match c.object, effect with
  | .subjectiveRight _, .acquireRight | .subjectiveRight _, .loseRight => True
  | .visitationRight _, .acquireRight | .visitationRight _, .loseRight => True
  | .obligation _, .releasedFromObligation | .obedienceDuty _, .releasedFromObligation
  | .massObligation _, .releasedFromObligation => True
  | .massOffering _, .releasedFromObligation => c.classifiedAsObligation c.object c.claimant c.interval
  | .massOffering _, .acquireRight | .massOffering _, .loseRight => c.classifiedAsSubjectiveRight c.object c.claimant c.interval
  | .territorialBoundary _ _ _, .acquireRight | .territorialBoundary _ _ _, .loseRight
  | .officeProvision _, .acquireRight | .officeProvision _, .loseRight =>
      c.classifiedAsSubjectiveRight c.object c.claimant c.interval
  | _, _ => False

def ApplicableCivilPrescriptionRuleByCanon197 (c : PrescriptionSubjectCase)
    (law : VersionId) (effect : CivilEffect) : Prop :=
  c.nationGoverns c.nation c.object c.interval c.claimant ∧
  c.civilRuleFor law c.nation c.object effect c.interval c.claimant ∧
  ¬ c.civilEffectConflictsWithDivineLaw law c.nation c.object effect c.interval c.claimant

/-- Reception of an identified applicable national civil rule is separate
from proof that its conditions are fulfilled in this particular case. -/
def ReceivesCivilPrescriptionByCanon197
    (c : PrescriptionSubjectCase) (effect : CivilEffect) : Prop :=
  (∃ law, ApplicableCivilPrescriptionRuleByCanon197 c law effect) ∧
  c.exceptionSurveyComplete ∧
  (∀ version : VersionId, ¬ c.canonicalException version c.object effect c.interval c.claimant) ∧
  ¬ ExcludedByCanon199 c ∧
  CivilEffectMatchesObjectByCanon197 c effect ∧
  VisitationObedienceScopeReviewedByCanon199 c

def CivilRequirementsForReceivedPrescriptionByCanon197 (c : PrescriptionSubjectCase)
    (effect : CivilEffect) : Prop :=
  ReceivesCivilPrescriptionByCanon197 c effect ∧
  ∃ law, ApplicableCivilPrescriptionRuleByCanon197 c law effect ∧
    c.civilRequirementsMet law c.nation c.object effect c.interval c.claimant

theorem unsurveyed_exceptions_do_not_establish_canon197_route
    (c : PrescriptionSubjectCase) (effect : CivilEffect)
    (unsurveyed : ¬ c.exceptionSurveyComplete) :
    ¬ ReceivesCivilPrescriptionByCanon197 c effect := by
  intro route
  exact unsurveyed route.2.1

theorem unknown_n7_scope_blocks_civil_reception
    (c : PrescriptionSubjectCase) (effect : CivilEffect)
    (missing : Not (VisitationObedienceScopeReviewedByCanon199 c)) :
    Not (ReceivesCivilPrescriptionByCanon197 c effect) :=
  fun route => missing route.2.2.2.2.2

theorem identified_canonical_exception_blocks_civil_reception
    (c : PrescriptionSubjectCase) (effect : CivilEffect)
    (version : VersionId)
    (excepted : c.canonicalException version c.object effect c.interval c.claimant) :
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
  have shape := route.2.2.2.2.1
  simp [CivilEffectMatchesObjectByCanon197, object] at shape

theorem divine_law_excludes_identified_subject
    (c : PrescriptionSubjectCase)
    (shape : RightOrObligationByCanon199 c c.object)
    (divine : c.divineNatural c.object ∨ c.divinePositive c.object) :
    ExcludedByCanon199 c := by
  rcases divine with natural | positive
  · exact .divineNatural c.object (Or.inl rfl) shape natural
  · exact .divinePositive c.object (Or.inl rfl) shape positive

theorem apostolic_privilege_exclusion_requires_identified_right
    (c : PrescriptionSubjectCase) (right : RightId)
    (object : c.object = .subjectiveRight right)
    (only : ObtainableOnlyByApostolicPrivilegeByCanon199 c right) :
    ExcludedByCanon199 c := .apostolicPrivilege right (Or.inl (Or.inl object)) only

theorem spiritual_life_excludes_identified_subject
    (c : PrescriptionSubjectCase)
    (spiritual : DirectSpiritualLifeRightOrObligationByCanon199 c c.object) :
    ExcludedByCanon199 c := .spiritualLife c.object (Or.inl rfl) spiritual

theorem certain_boundary_excludes_prescription
    (c : PrescriptionSubjectCase) (boundary : BoundaryId) (a b : TerritoryId)
    (object : c.object = .territorialBoundary boundary a b)
    (certain : CertainEcclesiasticalBoundaryByCanon199 c boundary a b) :
    ExcludedByCanon199 c := .territorialBoundary boundary a b (Or.inl object) certain

theorem mass_offering_excludes_prescription
    (c : PrescriptionSubjectCase) (id : MassOfferingId)
    (object : c.object = .massOffering id)
    (mass : c.actualMassOffering id c.interval) :
    ExcludedByCanon199 c := .massOffering id (Or.inl object) mass

theorem mass_obligation_excludes_prescription
    (c : PrescriptionSubjectCase) (id : ObligationId)
    (object : c.object = .massObligation id)
    (mass : c.actualMassObligation id c.interval) :
    ExcludedByCanon199 c := .massObligation id (Or.inl object) mass

theorem sacred_order_office_excludes_prescription
    (c : PrescriptionSubjectCase) (office : OfficeId)
    (object : c.object = .officeProvision office)
    (requires : SacredOrderExerciseOfficeByCanon199 c office) :
    ExcludedByCanon199 c := .sacredOrderOffice office (Or.inl object) requires

theorem visitation_or_obedience_excludes_total_loss_of_authority
    (c : PrescriptionSubjectCase)
    (caseEvidence : (∃ right, IdentifiedPrescriptionObjectByCanon199 c (.visitationRight right) ∧
      VisitationExclusionByCanon199 c right) ∨
      (∃ duty, IdentifiedPrescriptionObjectByCanon199 c (.obedienceDuty duty) ∧
        ObedienceExclusionByCanon199 c duty)) :
    ExcludedByCanon199 c := by
  rcases caseEvidence with ⟨right, identified, excludes⟩ | ⟨duty, identified, excludes⟩
  · exact .visitation right identified excludes
  · exact .obedience duty identified excludes

end CanonLaw.Stage4.PrescriptionSubjects
