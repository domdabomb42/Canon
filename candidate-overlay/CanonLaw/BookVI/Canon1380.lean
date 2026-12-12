import Std

namespace CanonLaw.BookVI.Canon1380

/- Canon 1380: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Statutory ground, general liability separate. -/
def simonySacramentOffenceGround (simony : Bool) (celebratesOrReceivesSacrament : Bool) : Bool :=
  (simony && celebratesOrReceivesSacrament)

/-- Sufficient local test: fixing celebratesOrReceivesSacrament = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem simonySacramentOffenceGround_blocked (simony : Bool) :
    simonySacramentOffenceGround simony false = false := by
  cases simony <;> decide

end CanonLaw.BookVI.Canon1380
