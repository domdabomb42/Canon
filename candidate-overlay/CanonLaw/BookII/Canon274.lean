import Std

namespace CanonLaw.BookII.Canon274

/- Canon 274: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: offices requiring orders/governance restricted to clerics; other requirements separate. -/
def reservedOfficeGate (requiresOrdersOrGovernance : Bool) (cleric : Bool) : Bool :=
  ((!requiresOrdersOrGovernance) || cleric)

/-- Sufficient local test: fixing cleric = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reservedOfficeGate_sufficient (requiresOrdersOrGovernance : Bool) :
    reservedOfficeGate requiresOrdersOrGovernance true = true := by
  cases requiresOrdersOrGovernance <;> decide

/-- §2: obligation to perform assigned function unless excused. -/
def entrustedFunctionDuty (cleric : Bool) (ordinaryEntrusted : Bool) (legitimateImpediment : Bool) : Bool :=
  (cleric && ordinaryEntrusted && (!legitimateImpediment))

/-- Sufficient local test: fixing legitimateImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem entrustedFunctionDuty_blocked (cleric : Bool) (ordinaryEntrusted : Bool) :
    entrustedFunctionDuty cleric ordinaryEntrusted true = false := by
  cases cleric <;> cases ordinaryEntrusted <;> decide

end CanonLaw.BookII.Canon274
