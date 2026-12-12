import Std

namespace CanonLaw.BookII.Canon445

/- Canon 445: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Council legislation local and subordinate. -/
def legislativeCompetenceGate (particularCouncil : Bool) (ownTerritory : Bool) (universalLawRespected : Bool) : Bool :=
  (particularCouncil && ownTerritory && universalLawRespected)

/-- Sufficient local test: fixing universalLawRespected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legislativeCompetenceGate_blocked (particularCouncil : Bool) (ownTerritory : Bool) :
    legislativeCompetenceGate particularCouncil ownTerritory false = false := by
  cases particularCouncil <;> cases ownTerritory <;> decide

/-- Council provides for pastoral needs and discipline, subject to universal law. -/
def particularCouncilPastoralDuty (particularCouncil : Bool) (ownTerritory : Bool) : Bool :=
  (particularCouncil && ownTerritory)

/-- Sufficient local test: fixing ownTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularCouncilPastoralDuty_blocked (particularCouncil : Bool) :
    particularCouncilPastoralDuty particularCouncil false = false := by
  cases particularCouncil <;> decide

end CanonLaw.BookII.Canon445
