import Std

namespace CanonLaw.BookII.Canon406

/- Canon 406: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: appointment obligation. -/
def vicarGeneralAppointmentDuty (coadjutorOrSpecialAuxiliary : Bool) : Bool :=
  coadjutorOrSpecialAuxiliary

/-- [p1] Priority for special mandates. -/
def specialMandatePriority (coadjutorOrSpecialAuxiliary : Bool) (taskRequiresSpecialMandate : Bool) : Bool :=
  (coadjutorOrSpecialAuxiliary && taskRequiresSpecialMandate)

/-- Sufficient local test: fixing taskRequiresSpecialMandate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialMandatePriority_blocked (coadjutorOrSpecialAuxiliary : Bool) :
    specialMandatePriority coadjutorOrSpecialAuxiliary false = false := by
  cases coadjutorOrSpecialAuxiliary <;> decide

/-- [p2] Vicar general or at least episcopal vicar, subject to §1. -/
def ordinaryAuxiliaryVicarAppointmentDuty (auxiliary : Bool) (noSpecialLetterProvision : Bool) : Bool :=
  (auxiliary && noSpecialLetterProvision)

/-- Sufficient local test: fixing noSpecialLetterProvision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryAuxiliaryVicarAppointmentDuty_blocked (auxiliary : Bool) :
    ordinaryAuxiliaryVicarAppointmentDuty auxiliary false = false := by
  cases auxiliary <;> decide

end CanonLaw.BookII.Canon406
