import Std

namespace CanonLaw.BookVI.Canon1379

/- Canon 1379: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 item 1: automatic interdict ground; clerics also suspension. -/
def nonPriestEucharistOffenceGround (notOrdainedPriest : Bool) (attemptsEucharisticSacrifice : Bool) : Bool :=
  (notOrdainedPriest && attemptsEucharisticSacrifice)

/-- Sufficient local test: fixing attemptsEucharisticSacrifice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonPriestEucharistOffenceGround_blocked (notOrdainedPriest : Bool) :
    nonPriestEucharistOffenceGround notOrdainedPriest false = false := by
  cases notOrdainedPriest <;> decide

/-- Specific interdict and cleric suspension grounds, liability separate. -/
def invalidAbsolutionOrHearingGround (unableToAbsolveValidly : Bool) (attemptsAbsolutionOrHearsConfession : Bool) (not1384Case : Bool) : Bool :=
  (unableToAbsolveValidly && attemptsAbsolutionOrHearsConfession && not1384Case)

/-- Sufficient local test: fixing not1384Case = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem invalidAbsolutionOrHearingGround_blocked (unableToAbsolveValidly : Bool) (attemptsAbsolutionOrHearsConfession : Bool) :
    invalidAbsolutionOrHearingGround unableToAbsolveValidly attemptsAbsolutionOrHearsConfession false = false := by
  cases unableToAbsolveValidly <;> cases attemptsAbsolutionOrHearsConfession <;> decide

/-- Cleric additional automatic suspension ground. -/
def clericAdditionalSuspensionGround (cleric : Bool) (offence1379p1 : Bool) : Bool :=
  (cleric && offence1379p1)

/-- Sufficient local test: fixing offence1379p1 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericAdditionalSuspensionGround_blocked (cleric : Bool) :
    clericAdditionalSuspensionGround cleric false = false := by
  cases cleric <;> decide

/-- Additional penalties including excommunication possible. -/
def additionalSacramentOffenceSanctionGate (offence1379p1 : Bool) (gravityWarrantsAdditional : Bool) : Bool :=
  (offence1379p1 && gravityWarrantsAdditional)

/-- Sufficient local test: fixing gravityWarrantsAdditional = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalSacramentOffenceSanctionGate_blocked (offence1379p1 : Bool) :
    additionalSacramentOffenceSanctionGate offence1379p1 false = false := by
  cases offence1379p1 <;> decide

/-- Reserved automatic excommunication ground; cleric may additionally be dismissed. -/
def attemptedSacredOrderReservedGround (attemptsToConferSacredOrderOnWoman : Bool) (womanAttemptsReceiveSacredOrder : Bool) : Bool :=
  (attemptsToConferSacredOrderOnWoman || womanAttemptsReceiveSacredOrder)

/-- Sufficient local test: fixing womanAttemptsReceiveSacredOrder = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem attemptedSacredOrderReservedGround_sufficient (attemptsToConferSacredOrderOnWoman : Bool) :
    attemptedSacredOrderReservedGround attemptsToConferSacredOrderOnWoman true = true := by
  cases attemptsToConferSacredOrderOnWoman <;> decide

/-- Suspension ground and possible additional expiatory sanctions. -/
def deliberateProhibitedAdministrationGround (deliberatelyAdministersSacrament : Bool) (recipientProhibited : Bool) : Bool :=
  (deliberatelyAdministersSacrament && recipientProhibited)

/-- Sufficient local test: fixing recipientProhibited = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deliberateProhibitedAdministrationGround_blocked (deliberatelyAdministersSacrament : Bool) :
    deliberateProhibitedAdministrationGround deliberatelyAdministersSacrament false = false := by
  cases deliberatelyAdministersSacrament <;> decide

/-- Residual just-penalty ground. -/
def residualSacramentSimulationGround (simulatesAdministration : Bool) (notEarlier1379Or1384Case : Bool) : Bool :=
  (simulatesAdministration && notEarlier1379Or1384Case)

/-- Sufficient local test: fixing notEarlier1379Or1384Case = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residualSacramentSimulationGround_blocked (simulatesAdministration : Bool) :
    residualSacramentSimulationGround simulatesAdministration false = false := by
  cases simulatesAdministration <;> decide

end CanonLaw.BookVI.Canon1379
