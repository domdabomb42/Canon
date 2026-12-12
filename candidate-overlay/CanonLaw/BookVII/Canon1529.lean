import Std

namespace CanonLaw.BookVII.Canon1529

/- Canon 1529: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Evidence ordinarily after joinder. -/
def earlyProofCollectionGate (issueJoined : Bool) (graveCause : Bool) : Bool :=
  (issueJoined || graveCause)

/-- Sufficient local test: fixing graveCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem earlyProofCollectionGate_sufficient (issueJoined : Bool) :
    earlyProofCollectionGate issueJoined true = true := by
  cases issueJoined <;> decide

end CanonLaw.BookVII.Canon1529
