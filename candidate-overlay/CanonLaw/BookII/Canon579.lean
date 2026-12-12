import Std

namespace CanonLaw.BookII.Canon579

/- Canon 579: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2020 amended wording: explicit validity gate. -/
def erectionValidityGate (diocesanBishop : Bool) (ownTerritory : Bool) (formalDecree : Bool) (priorWrittenApostolicPermission : Bool) : Bool :=
  (diocesanBishop && ownTerritory && formalDecree && priorWrittenApostolicPermission)

/-- Sufficient local test: fixing priorWrittenApostolicPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem erectionValidityGate_blocked (diocesanBishop : Bool) (ownTerritory : Bool) (formalDecree : Bool) :
    erectionValidityGate diocesanBishop ownTerritory formalDecree false = false := by
  cases diocesanBishop <;> cases ownTerritory <;> cases formalDecree <;> decide

end CanonLaw.BookII.Canon579
