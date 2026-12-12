import Std

namespace CanonLaw.BookII.Canon205

/- Canon 205: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann204-207_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Visible bonds of full communion. -/
def fullCommunionGate (baptized : Bool) (professionFaith : Bool) (sacramentalBond : Bool) (governanceBond : Bool) : Bool :=
  (baptized && professionFaith && sacramentalBond && governanceBond)

/-- Sufficient local test: fixing governanceBond = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fullCommunionGate_blocked (baptized : Bool) (professionFaith : Bool) (sacramentalBond : Bool) :
    fullCommunionGate baptized professionFaith sacramentalBond false = false := by
  cases baptized <;> cases professionFaith <;> cases sacramentalBond <;> decide

end CanonLaw.BookII.Canon205
