import Std

namespace CanonLaw.BookII.Canon523

/- Canon 523: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Without prejudice to religious appointment rule. -/
def freeConferralGate (diocesanBishop : Bool) (rightOfPresentationOrElection : Bool) : Bool :=
  (diocesanBishop && (!rightOfPresentationOrElection))

/-- Sufficient local test: fixing rightOfPresentationOrElection = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem freeConferralGate_blocked (diocesanBishop : Bool) :
    freeConferralGate diocesanBishop true = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon523
