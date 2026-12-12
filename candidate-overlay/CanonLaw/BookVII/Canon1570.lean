import Std

namespace CanonLaw.BookVII.Canon1570

/- Canon 1570: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Recall conditions. -/
def witnessRecallGate (beforePublication : Bool) (necessaryOrUseful : Bool) (noCollusionOrCorruptionDanger : Bool) : Bool :=
  (beforePublication && necessaryOrUseful && noCollusionOrCorruptionDanger)

/-- Sufficient local test: fixing noCollusionOrCorruptionDanger = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem witnessRecallGate_blocked (beforePublication : Bool) (necessaryOrUseful : Bool) :
    witnessRecallGate beforePublication necessaryOrUseful false = false := by
  cases beforePublication <;> cases necessaryOrUseful <;> decide

end CanonLaw.BookVII.Canon1570
