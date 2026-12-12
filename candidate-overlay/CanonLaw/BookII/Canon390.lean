import Std

namespace CanonLaw.BookII.Canon390

/- Canon 390: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Territorial permission gate. -/
def pontificalFunctionGate (diocesanBishop : Bool) (ownDiocese : Bool) (expressConsent : Bool) (reasonablyPresumedConsent : Bool) : Bool :=
  (diocesanBishop && (ownDiocese || expressConsent || reasonablyPresumedConsent))

/-- Sufficient local test: fixing diocesanBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pontificalFunctionGate_blocked (ownDiocese : Bool) (expressConsent : Bool) (reasonablyPresumedConsent : Bool) :
    pontificalFunctionGate false ownDiocese expressConsent reasonablyPresumedConsent = false := by
  cases ownDiocese <;> cases expressConsent <;> cases reasonablyPresumedConsent <;> decide

/-- Sufficient local test: fixing diocesanBishop = true, reasonablyPresumedConsent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pontificalFunctionGate_sufficient (ownDiocese : Bool) (expressConsent : Bool) :
    pontificalFunctionGate true ownDiocese expressConsent true = true := by
  cases ownDiocese <;> cases expressConsent <;> decide

end CanonLaw.BookII.Canon390
