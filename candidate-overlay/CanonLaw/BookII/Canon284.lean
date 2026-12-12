import Std

namespace CanonLaw.BookII.Canon284

/- Canon 284: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Garb under conference norms and lawful custom, with c.288 gate. -/
def garbDuty (cleric : Bool) (applicableUnder288 : Bool) : Bool :=
  (cleric && applicableUnder288)

/-- Sufficient local test: fixing applicableUnder288 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem garbDuty_blocked (cleric : Bool) :
    garbDuty cleric false = false := by
  cases cleric <;> decide

/-- Applicable conference norms and legitimate local customs govern garb. -/
def garbNormsDuty (cleric : Bool) (applicableUnder288 : Bool) : Bool :=
  (cleric && applicableUnder288)

/-- Sufficient local test: fixing applicableUnder288 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem garbNormsDuty_blocked (cleric : Bool) :
    garbNormsDuty cleric false = false := by
  cases cleric <;> decide

end CanonLaw.BookII.Canon284
