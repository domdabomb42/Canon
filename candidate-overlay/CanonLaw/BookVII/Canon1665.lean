import Std

namespace CanonLaw.BookVII.Canon1665

/- Canon 1665: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- After first witness new evidence only under 1600; earlier 1452 separate. -/
def lateOralProofGate (witnessAlreadyHeard : Bool) (satisfiesCanon1600 : Bool) : Bool :=
  ((!witnessAlreadyHeard) || satisfiesCanon1600)

/-- Sufficient local test: fixing satisfiesCanon1600 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lateOralProofGate_sufficient (witnessAlreadyHeard : Bool) :
    lateOralProofGate witnessAlreadyHeard true = true := by
  cases witnessAlreadyHeard <;> decide

end CanonLaw.BookVII.Canon1665
