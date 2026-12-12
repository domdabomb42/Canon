import Std

namespace CanonLaw.BookIII.Canon771

/- Canon 771: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: special outreach. -/
def outreachDuty (pastorOfSouls : Bool) (insufficientOrdinaryCare : Bool) : Bool :=
  (pastorOfSouls && insufficientOrdinaryCare)

/-- Sufficient local test: fixing insufficientOrdinaryCare = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem outreachDuty_blocked (pastorOfSouls : Bool) :
    outreachDuty pastorOfSouls false = false := by
  cases pastorOfSouls <;> decide

/-- [p2] Pastoral care extends to nonbelievers too. -/
def nonbelieverOutreachDuty (pastorOfSouls : Bool) (nonbelieversInTerritory : Bool) : Bool :=
  (pastorOfSouls && nonbelieversInTerritory)

/-- Sufficient local test: fixing nonbelieversInTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonbelieverOutreachDuty_blocked (pastorOfSouls : Bool) :
    nonbelieverOutreachDuty pastorOfSouls false = false := by
  cases pastorOfSouls <;> decide

end CanonLaw.BookIII.Canon771
