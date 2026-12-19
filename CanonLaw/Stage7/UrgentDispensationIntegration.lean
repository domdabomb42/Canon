import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookI.Canon87
import CanonLaw.BookII.Canon291

/-! Stage 7 Book I/II exception bridge. The urgent ordinary route under c.87
keeps the c.291 celibacy exception as an explicit blocking condition. This
proves only that the local emergency gate is blocked; it makes no judgment
about an actual dispensation or the full scope of reserved competence. -/
namespace CanonLaw.Stage7.UrgentDispensationIntegration

open CanonLaw.Ontology

structure UrgentDispensationCase where
  ordinary : PhysicalPersonId
  cleric : PhysicalPersonId
  event : EventId
  ordinaryGate : Bool
  romanPontiff : Bool
  qualifyingDisciplinaryLaw : Bool
  difficultRecourse : Bool
  graveHarmDelay : Bool
  seeUsuallyGrants : Bool
  lostClericalState : Bool
  invalidOrdinationDeclaration : Bool

def CelibacyNotImpliedByCanon291 (c : UrgentDispensationCase) : Bool :=
  CanonLaw.BookII.Canon291.celibacyDispensationNotImplied
    c.lostClericalState c.invalidOrdinationDeclaration

def UrgentOrdinaryRouteByCanon87 (c : UrgentDispensationCase) : Bool :=
  CanonLaw.BookI.Canon87.urgentOrdinaryMayDispense
    c.ordinaryGate c.qualifyingDisciplinaryLaw c.difficultRecourse
    c.graveHarmDelay c.seeUsuallyGrants (CelibacyNotImpliedByCanon291 c)

/-- If the c.291 celibacy non-implication condition holds for the same cleric,
c.87's urgent ordinary route is blocked even when all other emergency inputs
are true. -/
theorem canon291_exception_blocks_urgent_ordinary_route
    (c : UrgentDispensationCase)
    (ordinary : c.ordinaryGate = true)
    (qualifying : c.qualifyingDisciplinaryLaw = true)
    (recourse : c.difficultRecourse = true)
    (harm : c.graveHarmDelay = true)
    (usualGrant : c.seeUsuallyGrants = true)
    (lost : c.lostClericalState = true)
    (validOrdination : c.invalidOrdinationDeclaration = false) :
    CelibacyNotImpliedByCanon291 c = true ∧
      UrgentOrdinaryRouteByCanon87 c = false := by
  constructor
  · simp [CelibacyNotImpliedByCanon291,
      CanonLaw.BookII.Canon291.celibacyDispensationNotImplied, lost,
      validOrdination]
  · simp [UrgentOrdinaryRouteByCanon87,
      CanonLaw.BookI.Canon87.urgentOrdinaryMayDispense,
      CelibacyNotImpliedByCanon291,
      CanonLaw.BookII.Canon291.celibacyDispensationNotImplied, ordinary,
      qualifying, recourse, harm, usualGrant, lost, validOrdination]

/-- c.291's modeled exclusive competence is a separate papal-status fact; the
ordinary emergency gate does not generate it. -/
theorem papal_celibacy_competence_remains_separate
    (c : UrgentDispensationCase) (notRomanPontiff : c.romanPontiff = false) :
    CanonLaw.BookII.Canon291.celibacyDispensationCompetence
        c.romanPontiff = false := by
  simp [CanonLaw.BookII.Canon291.celibacyDispensationCompetence,
    notRomanPontiff]

/-- Concrete c.291 exception case. -/
theorem urgent_route_exception_counterexample :
    let c : UrgentDispensationCase := {
      ordinary := ⟨"ordinary-2"⟩
      cleric := ⟨"cleric-1"⟩
      event := ⟨"urgent-dispensation-event-1"⟩
      ordinaryGate := true
      romanPontiff := false
      qualifyingDisciplinaryLaw := true
      difficultRecourse := true
      graveHarmDelay := true
      seeUsuallyGrants := true
      lostClericalState := true
      invalidOrdinationDeclaration := false
    }
    CelibacyNotImpliedByCanon291 c = true ∧
      UrgentOrdinaryRouteByCanon87 c = false := by
  decide

end CanonLaw.Stage7.UrgentDispensationIntegration
