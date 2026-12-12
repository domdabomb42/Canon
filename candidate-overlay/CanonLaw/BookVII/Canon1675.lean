import Std

namespace CanonLaw.BookVII.Canon1675

/- Canon 1675: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prior to acceptance judge must ascertain breakdown. -/
def caseAcceptanceGate (irreparableMarriageFailure : Bool) (knownToJudge : Bool) : Bool :=
  (irreparableMarriageFailure && knownToJudge)

/-- Sufficient local test: fixing knownToJudge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem caseAcceptanceGate_blocked (irreparableMarriageFailure : Bool) :
    caseAcceptanceGate irreparableMarriageFailure false = false := by
  cases irreparableMarriageFailure <;> decide

end CanonLaw.BookVII.Canon1675
