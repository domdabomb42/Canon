import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookI.Canon144
import CanonLaw.BookIV.Canon882
import CanonLaw.BookIV.Canon883
import CanonLaw.BookIV.Canon966

/-! Stage 7 Book I/IV bridge for a specified faculty in one identified
confession event. The link from the canon 144 listed-faculty category to
confession faculty is an explicit case premise; positive/probable doubt and
common error do not establish that category by themselves. -/
namespace CanonLaw.Stage7.SpecifiedFacultyIntegration

open CanonLaw.Ontology

structure SpecifiedFacultyCase where
  event : EventId
  priest : Bool
  listedFacultyIsConfession : Bool
  commonError : Bool
  factOrLawError : Bool
  positiveProbableDoubt : Bool

def FacultySuppliedByCanon144 (c : SpecifiedFacultyCase) : Bool :=
  CanonLaw.BookI.Canon144.specifiedFacultySupplied
    c.listedFacultyIsConfession c.commonError c.factOrLawError
    c.positiveProbableDoubt

def AbsolutionMinisterGateByCanon966 (c : SpecifiedFacultyCase) : Bool :=
  CanonLaw.BookIV.Canon966.absolutionMinisterValidityGate
    c.priest (FacultySuppliedByCanon144 c)

/-- When the c.144 specified-faculty conditions supply the identified
confession faculty and the minister is a priest, the c.966 minister gate
passes. This is the minister condition only, not complete sacramental
validity. -/
theorem supplied_confession_faculty_satisfies_canon966_gate
    (c : SpecifiedFacultyCase) (priest : c.priest = true)
    (faculty : FacultySuppliedByCanon144 c = true) :
    AbsolutionMinisterGateByCanon966 c = true := by
  simp [AbsolutionMinisterGateByCanon966,
    CanonLaw.BookIV.Canon966.absolutionMinisterValidityGate, priest, faculty]

/-- Doubt alone does not supply the named faculty when the case does not
identify it as one of c.144 §2's listed faculties. -/
theorem doubt_without_listed_faculty_does_not_supply_confession_faculty
    (c : SpecifiedFacultyCase) (notListed : c.listedFacultyIsConfession = false) :
    FacultySuppliedByCanon144 c = false := by
  simp [FacultySuppliedByCanon144,
    CanonLaw.BookI.Canon144.specifiedFacultySupplied, notListed]

/-- Supplying a faculty does not remove c.966's separate priest condition. -/
theorem supplied_faculty_without_priest_fails_minister_gate
    (c : SpecifiedFacultyCase) (notPriest : c.priest = false)
    (faculty : FacultySuppliedByCanon144 c = true) :
    AbsolutionMinisterGateByCanon966 c = false := by
  simp [AbsolutionMinisterGateByCanon966,
    CanonLaw.BookIV.Canon966.absolutionMinisterValidityGate, notPriest, faculty]

/-- Concrete positive case with the same identified confession event. -/
theorem specified_faculty_positive_case :
    let c : SpecifiedFacultyCase := {
      event := ⟨"confession-event-1"⟩
      priest := true
      listedFacultyIsConfession := true
      commonError := false
      factOrLawError := true
      positiveProbableDoubt := true
    }
    FacultySuppliedByCanon144 c = true ∧
      AbsolutionMinisterGateByCanon966 c = true := by
  decide

/-! The same c.144 listed-faculty supply rule also explicitly names the
confirmation and c.883 faculties. The following cases keep each recipient,
minister, and event fixed and preserve the target canons' own eligibility
conditions. -/

structure ConfirmationFacultyCase where
  event : EventId
  bishop : Bool
  priest : Bool
  listedFacultyIsConfirmation : Bool
  commonError : Bool
  factOrLawError : Bool
  positiveProbableDoubt : Bool

def ConfirmationFacultySuppliedByCanon144 (c : ConfirmationFacultyCase) : Bool :=
  CanonLaw.BookI.Canon144.specifiedFacultySupplied
    c.listedFacultyIsConfirmation c.commonError c.factOrLawError
    c.positiveProbableDoubt

def ConfirmationMinisterGateByCanon882 (c : ConfirmationFacultyCase) : Bool :=
  CanonLaw.BookIV.Canon882.ministerValidityGate c.bishop c.priest
    (ConfirmationFacultySuppliedByCanon144 c)

/-- Supplied c.882 faculty plus priest status satisfies its minister gate;
the remaining validity requirements are outside this theorem. -/
theorem specified_confirmation_faculty_satisfies_canon882_gate
    (c : ConfirmationFacultyCase)
    (priest : c.priest = true)
    (faculty : ConfirmationFacultySuppliedByCanon144 c = true) :
    ConfirmationMinisterGateByCanon882 c = true := by
  simp [ConfirmationMinisterGateByCanon882,
    CanonLaw.BookIV.Canon882.ministerValidityGate, priest, faculty]

/-- A bishop satisfies c.882's minister route independently; c.144 faculty
supply does not erase the separate episcopal route. -/
theorem bishop_route_does_not_depend_on_supplied_faculty
    (c : ConfirmationFacultyCase) (bishop : c.bishop = true) :
    ConfirmationMinisterGateByCanon882 c = true := by
  simp [ConfirmationMinisterGateByCanon882,
    CanonLaw.BookIV.Canon882.ministerValidityGate, bishop]

structure InitiatingPresbyterFacultyCase where
  event : EventId
  presbyter : Bool
  listedFacultyIsCanon883 : Bool
  commonError : Bool
  factOrLawError : Bool
  positiveProbableDoubt : Bool
  baptizesPastInfancyOrReceivesFullCommunion : Bool
  sameRecipient : Bool

def Canon883FacultySuppliedByCanon144
    (c : InitiatingPresbyterFacultyCase) : Bool :=
  CanonLaw.BookI.Canon144.specifiedFacultySupplied
    c.listedFacultyIsCanon883 c.commonError c.factOrLawError
    c.positiveProbableDoubt

def InitiatingPresbyterRouteByCanons144And883
    (c : InitiatingPresbyterFacultyCase) : Bool :=
  CanonLaw.BookIV.Canon883.initiatingPresbyterFaculty
    c.presbyter (Canon883FacultySuppliedByCanon144 c)
    c.baptizesPastInfancyOrReceivesFullCommunion c.sameRecipient

/-- The c.144 supplied faculty fills the c.883 office/mandate input only
when the initiating presbyter and recipient-specific conditions also hold. -/
theorem supplied_canon883_faculty_composes_with_recipient_conditions
    (c : InitiatingPresbyterFacultyCase)
    (presbyter : c.presbyter = true)
    (faculty : Canon883FacultySuppliedByCanon144 c = true)
    (eligibleAction : c.baptizesPastInfancyOrReceivesFullCommunion = true)
    (sameRecipient : c.sameRecipient = true) :
    InitiatingPresbyterRouteByCanons144And883 c = true := by
  simp [InitiatingPresbyterRouteByCanons144And883,
    CanonLaw.BookIV.Canon883.initiatingPresbyterFaculty,
    presbyter, faculty, eligibleAction, sameRecipient]

/-- Faculty supply alone does not bypass the specific recipient conditions
of c.883's initiating-presbyter route. -/
theorem supplied_faculty_without_same_recipient_is_blocked
    (c : InitiatingPresbyterFacultyCase)
    (presbyter : c.presbyter = true)
    (faculty : Canon883FacultySuppliedByCanon144 c = true)
    (eligibleAction : c.baptizesPastInfancyOrReceivesFullCommunion = true)
    (differentRecipient : c.sameRecipient = false) :
    InitiatingPresbyterRouteByCanons144And883 c = false := by
  simp [InitiatingPresbyterRouteByCanons144And883,
    CanonLaw.BookIV.Canon883.initiatingPresbyterFaculty,
    presbyter, faculty, eligibleAction, differentRecipient]

end CanonLaw.Stage7.SpecifiedFacultyIntegration
