import Std

namespace CanonLaw.BookV.Canon1304

/- Canon 1304: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: acceptance validity requirement. -/
def foundationAcceptanceValidityGate (ordinaryWrittenPermission : Bool) : Bool :=
  ordinaryWrittenPermission

/-- §1: Ordinary must ascertain capacity and adequate revenue; validity of acceptance separately. -/
def ordinaryGrantFoundationPermissionGate (canMeetNewBurden : Bool) (canMeetExistingBurdens : Bool) (revenuesMatchBurdens : Bool) : Bool :=
  (canMeetNewBurden && canMeetExistingBurdens && revenuesMatchBurdens)

/-- Sufficient local test: fixing revenuesMatchBurdens = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryGrantFoundationPermissionGate_blocked (canMeetNewBurden : Bool) (canMeetExistingBurdens : Bool) :
    ordinaryGrantFoundationPermissionGate canMeetNewBurden canMeetExistingBurdens false = false := by
  cases canMeetNewBurden <;> cases canMeetExistingBurdens <;> decide

/-- §2: additional formation/acceptance conditions. -/
def particularFoundationConditionsCompetence (particularLaw : Bool) : Bool :=
  particularLaw

end CanonLaw.BookV.Canon1304
