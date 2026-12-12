import Std

namespace CanonLaw.BookII.Canon332

/- Canon 332: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: election and acceptance alone insufficient without episcopal character. -/
def obtainsSupremePower (legitimateElection : Bool) (acceptance : Bool) (episcopalConsecration : Bool) : Bool :=
  (legitimateElection && acceptance && episcopalConsecration)

/-- Sufficient local test: fixing episcopalConsecration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem obtainsSupremePower_blocked (legitimateElection : Bool) (acceptance : Bool) :
    obtainsSupremePower legitimateElection acceptance false = false := by
  cases legitimateElection <;> cases acceptance <;> decide

/-- §2: no external acceptance required. -/
def resignationValid (free : Bool) (properlyManifested : Bool) : Bool :=
  (free && properlyManifested)

/-- Sufficient local test: fixing properlyManifested = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem resignationValid_blocked (free : Bool) :
    resignationValid free false = false := by
  cases free <;> decide

/-- [p1] Immediate episcopal ordination; election alone does not confer full power. -/
def unconsecratedElectOrdinationDuty (legitimateElection : Bool) (accepted : Bool) (episcopalCharacter : Bool) : Bool :=
  (legitimateElection && accepted && (!episcopalCharacter))

/-- Sufficient local test: fixing episcopalCharacter = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unconsecratedElectOrdinationDuty_blocked (legitimateElection : Bool) (accepted : Bool) :
    unconsecratedElectOrdinationDuty legitimateElection accepted true = false := by
  cases legitimateElection <;> cases accepted <;> decide

end CanonLaw.BookII.Canon332
