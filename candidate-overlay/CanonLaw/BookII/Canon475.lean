import Std

namespace CanonLaw.BookII.Canon475

/- Canon 475: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: mandatory appointment. -/
def vicarGeneralAppointmentDuty (dioceseExists : Bool) : Bool :=
  dioceseExists

/-- [p2] Default one vicar general; qualified exception. -/
def multipleVicarsGeneralGate (diocesanBishop : Bool) (sizePopulationOrPastoralReason : Bool) : Bool :=
  (diocesanBishop && sizePopulationOrPastoralReason)

/-- Sufficient local test: fixing sizePopulationOrPastoralReason = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem multipleVicarsGeneralGate_blocked (diocesanBishop : Bool) :
    multipleVicarsGeneralGate diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon475
