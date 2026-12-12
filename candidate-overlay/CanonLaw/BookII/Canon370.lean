import Std

namespace CanonLaw.BookII.Canon370

/- Canon 370: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Proper pastor analogy. -/
def properPastoralGovernance (territorialPrelateOrAbbot : Bool) (assignedCommunity : Bool) : Bool :=
  (territorialPrelateOrAbbot && assignedCommunity)

/-- Sufficient local test: fixing assignedCommunity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem properPastoralGovernance_blocked (territorialPrelateOrAbbot : Bool) :
    properPastoralGovernance territorialPrelateOrAbbot false = false := by
  cases territorialPrelateOrAbbot <;> decide

end CanonLaw.BookII.Canon370
