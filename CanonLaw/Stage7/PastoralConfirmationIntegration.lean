import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon530
import CanonLaw.BookIV.Canon883

/-! Stage 7 Book II/IV bridge for canon 530's entrusted pastoral function
and canon 883's danger-of-death faculty. Both predicates concern one identified
minister and confirmation event, but the pastoral role does not create the
faculty; priest status and danger of death remain explicit. -/
namespace CanonLaw.Stage7.PastoralConfirmationIntegration

open CanonLaw.Ontology

structure PastoralConfirmationCase where
  minister : PhysicalPersonId
  parish : JuridicPersonId
  event : EventId
  isPastor : Bool
  entrustedParish : Bool
  isPriest : Bool
  dangerOfDeath : Bool

def EntrustedDangerConfirmationByCanon530 (c : PastoralConfirmationCase) : Bool :=
  CanonLaw.BookII.Canon530.deathDangerConfirmationEntrustedFunction
    c.isPastor c.entrustedParish c.dangerOfDeath

def ConfirmationFacultyByCanon883 (c : PastoralConfirmationCase) : Bool :=
  CanonLaw.BookIV.Canon883.deathFaculty c.isPriest c.dangerOfDeath

/-- For the same minister and danger-of-death event, the entrusted pastoral
function and c.883 faculty are both established when the explicit pastoral,
priest, parish, and danger facts hold. -/
theorem entrusted_pastor_and_death_faculty_coincide_in_case
    (c : PastoralConfirmationCase)
    (pastor : c.isPastor = true)
    (parish : c.entrustedParish = true)
    (priest : c.isPriest = true)
    (danger : c.dangerOfDeath = true) :
    EntrustedDangerConfirmationByCanon530 c = true ∧
      ConfirmationFacultyByCanon883 c = true := by
  constructor
  · simp [EntrustedDangerConfirmationByCanon530,
      CanonLaw.BookII.Canon530.deathDangerConfirmationEntrustedFunction,
      pastor, parish, danger]
  · simp [ConfirmationFacultyByCanon883,
      CanonLaw.BookIV.Canon883.deathFaculty, priest, danger]

/-- The c.883 faculty is not limited to pastors with an entrusted parish
function: a non-pastor priest in danger of death still passes its local gate. -/
theorem death_faculty_does_not_require_entrusted_parish_function
    (c : PastoralConfirmationCase)
    (notPastor : c.isPastor = false)
    (priest : c.isPriest = true)
    (danger : c.dangerOfDeath = true) :
    EntrustedDangerConfirmationByCanon530 c = false ∧
      ConfirmationFacultyByCanon883 c = true := by
  constructor
  · simp [EntrustedDangerConfirmationByCanon530,
      CanonLaw.BookII.Canon530.deathDangerConfirmationEntrustedFunction,
      notPastor]
  · simp [ConfirmationFacultyByCanon883,
      CanonLaw.BookIV.Canon883.deathFaculty, priest, danger]

/-- Concrete positive same-minister case. -/
theorem pastor_confirmation_positive_case :
    let c : PastoralConfirmationCase := {
      minister := ⟨"pastor-1"⟩
      parish := ⟨"parish-1"⟩
      event := ⟨"confirmation-danger-1"⟩
      isPastor := true
      entrustedParish := true
      isPriest := true
      dangerOfDeath := true
    }
    EntrustedDangerConfirmationByCanon530 c = true ∧
      ConfirmationFacultyByCanon883 c = true := by
  decide

end CanonLaw.Stage7.PastoralConfirmationIntegration
