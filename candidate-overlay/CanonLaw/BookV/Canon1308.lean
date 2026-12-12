import Std

namespace CanonLaw.BookV.Canon1308

/- Canon 1308: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 as amended 2022: cause requirement; competence separate. -/
def massReductionCauseGate (justCause : Bool) (necessaryCause : Bool) : Bool :=
  (justCause && necessaryCause)

/-- Sufficient local test: fixing necessaryCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem massReductionCauseGate_blocked (justCause : Bool) :
    massReductionCauseGate justCause false = false := by
  cases justCause <;> decide

/-- §1 as amended 2022: competent authority classification, actual reduction separate. -/
def reductionReservedAuthorityGate (justNecessaryCause : Bool) (diocesanBishop : Bool) (competentSupremeModerator : Bool) : Bool :=
  (justNecessaryCause && (diocesanBishop || competentSupremeModerator))

/-- Sufficient local test: fixing justNecessaryCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reductionReservedAuthorityGate_blocked (diocesanBishop : Bool) (competentSupremeModerator : Bool) :
    reductionReservedAuthorityGate false diocesanBishop competentSupremeModerator = false := by
  cases diocesanBishop <;> cases competentSupremeModerator <;> decide

/-- Sufficient local test: fixing justNecessaryCause = true, competentSupremeModerator = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reductionReservedAuthorityGate_sufficient (diocesanBishop : Bool) :
    reductionReservedAuthorityGate true diocesanBishop true = true := by
  cases diocesanBishop <;> decide

/-- §§2,4 as amended 2022: limited legacy reduction. -/
def legacyMassReductionGate (competentAuthority : Bool) (justNecessaryCause : Bool) (independentlyFoundedLegacy : Bool) (revenueDiminished : Bool) (causeContinues : Bool) (noEnforceableSupplement : Bool) (legitimateOfferingLimit : Bool) : Bool :=
  (competentAuthority && justNecessaryCause && independentlyFoundedLegacy && revenueDiminished && causeContinues && noEnforceableSupplement && legitimateOfferingLimit)

/-- Sufficient local test: fixing legitimateOfferingLimit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legacyMassReductionGate_blocked (competentAuthority : Bool) (justNecessaryCause : Bool) (independentlyFoundedLegacy : Bool) (revenueDiminished : Bool) (causeContinues : Bool) (noEnforceableSupplement : Bool) :
    legacyMassReductionGate competentAuthority justNecessaryCause independentlyFoundedLegacy revenueDiminished causeContinues noEnforceableSupplement false = false := by
  cases competentAuthority <;> cases justNecessaryCause <;> cases independentlyFoundedLegacy <;> cases revenueDiminished <;> cases causeContinues <;> cases noEnforceableSupplement <;> decide

/-- §§3,4 as amended 2022: institute revenue route. -/
def instituteMassReductionGate (competentAuthority : Bool) (justNecessaryCause : Bool) (instituteObligation : Bool) (revenueInsufficientForProperPurpose : Bool) : Bool :=
  (competentAuthority && justNecessaryCause && instituteObligation && revenueInsufficientForProperPurpose)

/-- Sufficient local test: fixing revenueInsufficientForProperPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteMassReductionGate_blocked (competentAuthority : Bool) (justNecessaryCause : Bool) (instituteObligation : Bool) :
    instituteMassReductionGate competentAuthority justNecessaryCause instituteObligation false = false := by
  cases competentAuthority <;> cases justNecessaryCause <;> cases instituteObligation <;> decide

end CanonLaw.BookV.Canon1308
