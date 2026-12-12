import Std

namespace CanonLaw.BookVII.Canon1410

/- Canon 1410: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Forum by location of object. -/
def objectLocationForum (objectLocatedInTerritory : Bool) (actionAgainstObjectOrDamages : Bool) : Bool :=
  (objectLocatedInTerritory && actionAgainstObjectOrDamages)

/-- Sufficient local test: fixing actionAgainstObjectOrDamages = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem objectLocationForum_blocked (objectLocatedInTerritory : Bool) :
    objectLocationForum objectLocatedInTerritory false = false := by
  cases objectLocatedInTerritory <;> decide

end CanonLaw.BookVII.Canon1410
