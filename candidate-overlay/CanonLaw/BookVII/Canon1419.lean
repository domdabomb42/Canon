import Std

namespace CanonLaw.BookVII.Canon1419

/- Canon 1419: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: appellate tribunal judges first instance. -/
def appellateFirstInstance (juridicPersonRepresentedByBishop : Bool) (rightsOrTemporalGoodsAtIssue : Bool) : Bool :=
  (juridicPersonRepresentedByBishop && rightsOrTemporalGoodsAtIssue)

/-- Sufficient local test: fixing rightsOrTemporalGoodsAtIssue = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appellateFirstInstance_blocked (juridicPersonRepresentedByBishop : Bool) :
    appellateFirstInstance juridicPersonRepresentedByBishop false = false := by
  cases juridicPersonRepresentedByBishop <;> decide

/-- §1: ordinary first-instance authority personally or through lawful delegates. -/
def diocesanBishopFirstInstanceGate (diocesanCase : Bool) (noExpressException : Bool) : Bool :=
  (diocesanCase && noExpressException)

/-- Sufficient local test: fixing noExpressException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanBishopFirstInstanceGate_blocked (diocesanCase : Bool) :
    diocesanBishopFirstInstanceGate diocesanCase false = false := by
  cases diocesanCase <;> decide

end CanonLaw.BookVII.Canon1419
