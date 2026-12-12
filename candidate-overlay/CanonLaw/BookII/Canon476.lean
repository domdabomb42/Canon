import Std

namespace CanonLaw.BookII.Canon476

/- Canon 476: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Optional appointment within specified scope. -/
def episcopalVicarAppointmentGate (diocesanBishop : Bool) (governanceRequires : Bool) : Bool :=
  (diocesanBishop && governanceRequires)

/-- Sufficient local test: fixing governanceRequires = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem episcopalVicarAppointmentGate_blocked (diocesanBishop : Bool) :
    episcopalVicarAppointmentGate diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon476
