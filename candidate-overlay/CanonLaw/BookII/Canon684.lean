import Std

namespace CanonLaw.BookII.Canon684

/- Canon 684: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: institute-to-institute transfer. -/
def transferGrantGate (perpetuallyProfessed : Bool) (bothSupremeModeratorsGrant : Bool) (bothCouncilsConsent : Bool) : Bool :=
  (perpetuallyProfessed && bothSupremeModeratorsGrant && bothCouncilsConsent)

/-- Sufficient local test: fixing bothCouncilsConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferGrantGate_blocked (perpetuallyProfessed : Bool) (bothSupremeModeratorsGrant : Bool) :
    transferGrantGate perpetuallyProfessed bothSupremeModeratorsGrant false = false := by
  cases perpetuallyProfessed <;> cases bothSupremeModeratorsGrant <;> decide

/-- §2: before profession in receiving institute. -/
def transferProbationMinimum (years : Nat) : Bool :=
  (decide (years ≥ 3))

/-- [p2] Return to originating institute unless indult obtained. -/
def transferReturnDuty (probationCompleted : Bool) (professionRefusedOrDenied : Bool) (secularizationIndult : Bool) : Bool :=
  (probationCompleted && professionRefusedOrDenied && (!secularizationIndult))

/-- Sufficient local test: fixing secularizationIndult = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferReturnDuty_blocked (probationCompleted : Bool) (professionRefusedOrDenied : Bool) :
    transferReturnDuty probationCompleted professionRefusedOrDenied true = false := by
  cases probationCompleted <;> cases professionRefusedOrDenied <;> decide

/-- [p3] No new profession required. -/
def autonomousMonasteryTransferGate (sameInstituteFederationOrConfederation : Bool) (bothMajorSuperiorsConsent : Bool) (receivingChapterConsent : Bool) (otherProperLawObserved : Bool) : Bool :=
  (sameInstituteFederationOrConfederation && bothMajorSuperiorsConsent && receivingChapterConsent && otherProperLawObserved)

/-- Sufficient local test: fixing otherProperLawObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem autonomousMonasteryTransferGate_blocked (sameInstituteFederationOrConfederation : Bool) (bothMajorSuperiorsConsent : Bool) (receivingChapterConsent : Bool) :
    autonomousMonasteryTransferGate sameInstituteFederationOrConfederation bothMajorSuperiorsConsent receivingChapterConsent false = false := by
  cases sameInstituteFederationOrConfederation <;> cases bothMajorSuperiorsConsent <;> cases receivingChapterConsent <;> decide

/-- [p4] Proper law sets probation manner and duration subject to minimum. -/
def transferProbationProperLawDuty (interInstituteTransfer : Bool) : Bool :=
  interInstituteTransfer

/-- [p5] Holy See permission and directives. -/
def crossTypeReligiousTransferGate (religiousToSecularOrSocietyOrReverse : Bool) (apostolicPermission : Bool) (mandatesObserved : Bool) : Bool :=
  (religiousToSecularOrSocietyOrReverse && apostolicPermission && mandatesObserved)

/-- Sufficient local test: fixing mandatesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem crossTypeReligiousTransferGate_blocked (religiousToSecularOrSocietyOrReverse : Bool) (apostolicPermission : Bool) :
    crossTypeReligiousTransferGate religiousToSecularOrSocietyOrReverse apostolicPermission false = false := by
  cases religiousToSecularOrSocietyOrReverse <;> cases apostolicPermission <;> decide

end CanonLaw.BookII.Canon684
