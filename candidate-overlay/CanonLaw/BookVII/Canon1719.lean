import Std

namespace CanonLaw.BookVII.Canon1719

/- Canon 1719: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Preserve investigative records in secret archive if not needed for process. -/
def secretArchiveDuty (investigativeMaterials : Bool) (notNeededForProcess : Bool) : Bool :=
  (investigativeMaterials && notNeededForProcess)

/-- Sufficient local test: fixing notNeededForProcess = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secretArchiveDuty_blocked (investigativeMaterials : Bool) :
    secretArchiveDuty investigativeMaterials false = false := by
  cases investigativeMaterials <;> decide

end CanonLaw.BookVII.Canon1719
