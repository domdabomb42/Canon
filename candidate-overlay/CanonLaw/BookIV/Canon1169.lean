import Std

namespace CanonLaw.BookIV.Canon1169

/- Canon 1169: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ministerial validity gate. -/
def dedicationMinisterGate (bishop : Bool) (priest : Bool) (priestAuthorized : Bool) : Bool :=
  (bishop || (priest && priestAuthorized))

/-- Sufficient local test: fixing bishop = false, priestAuthorized = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dedicationMinisterGate_blocked (priest : Bool) :
    dedicationMinisterGate false priest false = false := by
  cases priest <;> decide

/-- Sufficient local test: fixing bishop = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dedicationMinisterGate_sufficient (priest : Bool) (priestAuthorized : Bool) :
    dedicationMinisterGate true priest priestAuthorized = true := by
  cases priest <;> cases priestAuthorized <;> decide

/-- p2: Ordinary blessing permission. -/
def presbyterBlessingPermission (presbyter : Bool) (blessingReservedPopeOrBishop : Bool) : Bool :=
  (presbyter && (!blessingReservedPopeOrBishop))

/-- Sufficient local test: fixing blessingReservedPopeOrBishop = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presbyterBlessingPermission_blocked (presbyter : Bool) :
    presbyterBlessingPermission presbyter true = false := by
  cases presbyter <;> decide

/-- p3: Express authorization required for deacon. -/
def deaconBlessingPermission (deacon : Bool) (expresslyPermittedByLaw : Bool) : Bool :=
  (deacon && expresslyPermittedByLaw)

/-- Sufficient local test: fixing expresslyPermittedByLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deaconBlessingPermission_blocked (deacon : Bool) :
    deaconBlessingPermission deacon false = false := by
  cases deacon <;> decide

end CanonLaw.BookIV.Canon1169
