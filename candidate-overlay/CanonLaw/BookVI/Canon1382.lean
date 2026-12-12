import Std

namespace CanonLaw.BookVI.Canon1382

/- Canon 1382: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: reserved automatic excommunication ground. -/
def speciesOffenceGround (discardsConsecratedSpecies : Bool) (sacrilegiousTakingOrRetention : Bool) : Bool :=
  (discardsConsecratedSpecies || sacrilegiousTakingOrRetention)

/-- Sufficient local test: fixing sacrilegiousTakingOrRetention = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem speciesOffenceGround_sufficient (discardsConsecratedSpecies : Bool) :
    speciesOffenceGround discardsConsecratedSpecies true = true := by
  cases discardsConsecratedSpecies <;> decide

/-- Penalty according to gravity whether within or outside celebration. -/
def sacrilegiousConsecrationGround (consecratesAtLeastOneElement : Bool) (sacrilegiousPurpose : Bool) : Bool :=
  (consecratesAtLeastOneElement && sacrilegiousPurpose)

/-- Sufficient local test: fixing sacrilegiousPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacrilegiousConsecrationGround_blocked (consecratesAtLeastOneElement : Bool) :
    sacrilegiousConsecrationGround consecratesAtLeastOneElement false = false := by
  cases consecratesAtLeastOneElement <;> decide

/-- Cleric may incur additional penalty including dismissal; not automatic dismissal. -/
def speciesClericalAdditionalPenaltyGate (offence1382p1 : Bool) (cleric : Bool) : Bool :=
  (offence1382p1 && cleric)

/-- Sufficient local test: fixing cleric = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem speciesClericalAdditionalPenaltyGate_blocked (offence1382p1 : Bool) :
    speciesClericalAdditionalPenaltyGate offence1382p1 false = false := by
  cases offence1382p1 <;> decide

end CanonLaw.BookVI.Canon1382
