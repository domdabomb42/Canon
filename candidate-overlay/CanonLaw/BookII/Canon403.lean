import Std

namespace CanonLaw.BookII.Canon403

/- Canon 403: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: contrasted with auxiliary in §1. -/
def successionRight (coadjutorBishop : Bool) : Bool :=
  coadjutorBishop

/-- [p1] Need-based appointment; no succession right follows. -/
def auxiliaryAppointmentRoute (diocesanBishop : Bool) (requestsAuxiliary : Bool) (pastoralNeed : Bool) : Bool :=
  (diocesanBishop && requestsAuxiliary && pastoralNeed)

/-- Sufficient local test: fixing pastoralNeed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem auxiliaryAppointmentRoute_blocked (diocesanBishop : Bool) (requestsAuxiliary : Bool) :
    auxiliaryAppointmentRoute diocesanBishop requestsAuxiliary false = false := by
  cases diocesanBishop <;> cases requestsAuxiliary <;> decide

/-- [p2] Possibility of auxiliary with special faculties; actual grant separate. -/
def specialAuxiliaryRoute (seriousCircumstances : Bool) : Bool :=
  seriousCircumstances

end CanonLaw.BookII.Canon403
