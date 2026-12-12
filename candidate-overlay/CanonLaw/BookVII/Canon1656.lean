import Std

namespace CanonLaw.BookVII.Canon1656

/- Canon 1656: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: oral process permitted. -/
def oralProcessGate (notExcludedByLaw : Bool) (noPartyRequestsOrdinaryProcess : Bool) : Bool :=
  (notExcludedByLaw && noPartyRequestsOrdinaryProcess)

/-- Sufficient local test: fixing noPartyRequestsOrdinaryProcess = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralProcessGate_blocked (notExcludedByLaw : Bool) :
    oralProcessGate notExcludedByLaw false = false := by
  cases notExcludedByLaw <;> decide

/-- p2: Invalid judicial acts; separate from ordinary request rule. -/
def unauthorizedOralProcessNullity (oralProcess : Bool) (legallyExcluded : Bool) : Bool :=
  (oralProcess && legallyExcluded)

/-- Sufficient local test: fixing legallyExcluded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unauthorizedOralProcessNullity_blocked (oralProcess : Bool) :
    unauthorizedOralProcessNullity oralProcess false = false := by
  cases oralProcess <;> decide

end CanonLaw.BookVII.Canon1656
