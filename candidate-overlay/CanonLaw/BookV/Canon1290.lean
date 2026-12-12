import Std

namespace CanonLaw.BookV.Canon1290

/- Canon 1290: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Reception of territorial contract norms subject to exceptions. -/
def civilContractNormReception (subjectToChurchGovernance : Bool) (noDivineLawConflict : Bool) (noCanonLawException : Bool) : Bool :=
  (subjectToChurchGovernance && noDivineLawConflict && noCanonLawException)

/-- Sufficient local test: fixing noCanonLawException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilContractNormReception_blocked (subjectToChurchGovernance : Bool) (noDivineLawConflict : Bool) :
    civilContractNormReception subjectToChurchGovernance noDivineLawConflict false = false := by
  cases subjectToChurchGovernance <;> cases noDivineLawConflict <;> decide

end CanonLaw.BookV.Canon1290
