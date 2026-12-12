import Std

namespace CanonLaw.BookIV.Canon982

/- Canon 982: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Necessary conditions for absolution of false solicitation accusation. -/
def falseAccusationAbsolutionGate (falseAccusationRetracted : Bool) (readyRepairDamage : Bool) : Bool :=
  (falseAccusationRetracted && readyRepairDamage)

/-- Sufficient local test: fixing readyRepairDamage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem falseAccusationAbsolutionGate_blocked (falseAccusationRetracted : Bool) :
    falseAccusationAbsolutionGate falseAccusationRetracted false = false := by
  cases falseAccusationRetracted <;> decide

end CanonLaw.BookIV.Canon982
