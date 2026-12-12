import Std

namespace CanonLaw.BookVII.Canon1560

/- Canon 1560: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: witnesses separately examined, confrontation exception. -/
def separateWitnessExamination (multipleWitnesses : Bool) : Bool :=
  multipleWitnesses

/-- p2: Judge may arrange comparison after addressing discord and scandal insofar possible. -/
def witnessConfrontationPermission (graveDisagreement : Bool) (discordScandalRemovedAsPossible : Bool) : Bool :=
  (graveDisagreement && discordScandalRemovedAsPossible)

/-- Sufficient local test: fixing discordScandalRemovedAsPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem witnessConfrontationPermission_blocked (graveDisagreement : Bool) :
    witnessConfrontationPermission graveDisagreement false = false := by
  cases graveDisagreement <;> decide

end CanonLaw.BookVII.Canon1560
