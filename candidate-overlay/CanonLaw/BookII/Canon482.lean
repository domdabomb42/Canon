import Std

namespace CanonLaw.BookII.Canon482

/- Canon 482: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Appointment mandated. -/
def chancellorDuty (curiaExists : Bool) : Bool :=
  curiaExists

/-- [p2] Conditional appointment. -/
def viceChancellorAppointmentGate (curia : Bool) (needAssistant : Bool) : Bool :=
  (curia && needAssistant)

/-- Sufficient local test: fixing needAssistant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem viceChancellorAppointmentGate_blocked (curia : Bool) :
    viceChancellorAppointmentGate curia false = false := by
  cases curia <;> decide

/-- [p3] Both legal functions by office. -/
def chancellorNotarySecretaryByOffice (chancellorOrViceChancellor : Bool) : Bool :=
  chancellorOrViceChancellor

/-- [p2] Optional vice-chancellor where needed. -/
def viceChancellorAppointmentRoute (curia : Bool) (needAssistant : Bool) : Bool :=
  (curia && needAssistant)

/-- Sufficient local test: fixing needAssistant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem viceChancellorAppointmentRoute_blocked (curia : Bool) :
    viceChancellorAppointmentRoute curia false = false := by
  cases curia <;> decide

/-- [p3] Notary and curial secretary by office. -/
def chancellorNotaryByOffice (chancellorOrViceChancellor : Bool) : Bool :=
  chancellorOrViceChancellor

end CanonLaw.BookII.Canon482
