import Std

namespace CanonLaw.BookVII.Canon1487

/- Canon 1487: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Judge may remove advocate/procurator. -/
def judicialRemovalGate (graveCause : Bool) (decree : Bool) : Bool :=
  (graveCause && decree)

/-- Sufficient local test: fixing decree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialRemovalGate_blocked (graveCause : Bool) :
    judicialRemovalGate graveCause false = false := by
  cases graveCause <;> decide

end CanonLaw.BookVII.Canon1487
