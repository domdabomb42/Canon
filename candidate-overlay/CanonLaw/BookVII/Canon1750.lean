import Std

namespace CanonLaw.BookVII.Canon1750

/- Canon 1750: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Repeat exhortation after required consultation. -/
def renewedExhortationDuty (proposalMaintained : Bool) (properPastorsConsulted : Bool) (transferStillJudgedNecessary : Bool) : Bool :=
  (proposalMaintained && properPastorsConsulted && transferStillJudgedNecessary)

/-- Sufficient local test: fixing transferStillJudgedNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem renewedExhortationDuty_blocked (proposalMaintained : Bool) (properPastorsConsulted : Bool) :
    renewedExhortationDuty proposalMaintained properPastorsConsulted false = false := by
  cases proposalMaintained <;> cases properPastorsConsulted <;> decide

end CanonLaw.BookVII.Canon1750
