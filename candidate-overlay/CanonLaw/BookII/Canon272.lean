import Std

namespace CanonLaw.BookII.Canon272

/- Canon 272: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Necessary gates for administrator excardination/incardination or move permission. -/
def administratorTransferGate (vacantYears : Nat) (consultorsConsent : Bool) : Bool :=
  ((decide (vacantYears ≥ 1)) && consultorsConsent)

/-- Local competence to grant incardination, excardination or relocation; full year and consent necessary. -/
def administratorTransferPermission (diocesanAdministrator : Bool) (seeVacantFullYear : Bool) (consultorsConsent : Bool) : Bool :=
  (diocesanAdministrator && seeVacantFullYear && consultorsConsent)

/-- Sufficient local test: fixing consultorsConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorTransferPermission_blocked (diocesanAdministrator : Bool) (seeVacantFullYear : Bool) :
    administratorTransferPermission diocesanAdministrator seeVacantFullYear false = false := by
  cases diocesanAdministrator <;> cases seeVacantFullYear <;> decide

end CanonLaw.BookII.Canon272
