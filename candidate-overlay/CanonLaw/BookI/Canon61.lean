import Std

namespace CanonLaw.BookI.Canon61

/- Canon 61: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default third-party request without assent. -/
def thirdPartyRequestAllowed (contraryEvidence : Bool) : Bool :=
  (!contraryEvidence)

/-- Acceptance not necessary under default; separate issuance/execution effect under c.62. -/
def effectiveBeforeAcceptance (otherwiseEvident : Bool) (contraryClause : Bool) : Bool :=
  ((!otherwiseEvident) && (!contraryClause))

/-- Sufficient local test: fixing contraryClause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem effectiveBeforeAcceptance_blocked (otherwiseEvident : Bool) :
    effectiveBeforeAcceptance otherwiseEvident true = false := by
  cases otherwiseEvident <;> decide

/-- Contrary clauses can displace default third-party request/acceptance rule. -/
def assentException (contraryClause : Bool) : Bool :=
  contraryClause

end CanonLaw.BookI.Canon61
