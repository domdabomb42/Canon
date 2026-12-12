import Std

namespace CanonLaw.BookV.Canon1289

/- Canon 1289: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Restitution where harm from arbitrary withdrawal. -/
def withdrawalRestitutionDuty (arbitraryWithdrawal : Bool) (churchHarmed : Bool) : Bool :=
  (arbitraryWithdrawal && churchHarmed)

/-- Sufficient local test: fixing churchHarmed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem withdrawalRestitutionDuty_blocked (arbitraryWithdrawal : Bool) :
    withdrawalRestitutionDuty arbitraryWithdrawal false = false := by
  cases arbitraryWithdrawal <;> decide

/-- No arbitrary resignation even without office title. -/
def arbitraryWithdrawalProhibited (administrator : Bool) (acceptedFunction : Bool) (arbitraryWithdrawal : Bool) : Bool :=
  (administrator && acceptedFunction && arbitraryWithdrawal)

/-- Sufficient local test: fixing arbitraryWithdrawal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem arbitraryWithdrawalProhibited_blocked (administrator : Bool) (acceptedFunction : Bool) :
    arbitraryWithdrawalProhibited administrator acceptedFunction false = false := by
  cases administrator <;> cases acceptedFunction <;> decide

end CanonLaw.BookV.Canon1289
