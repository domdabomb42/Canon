import Std

namespace CanonLaw.BookIV.Canon1122

/- Canon 1122: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: marriage noted in baptism register. -/
def baptismRegisterAnnotationDuty (marriageCelebrated : Bool) (baptismRecordIdentified : Bool) : Bool :=
  (marriageCelebrated && baptismRecordIdentified)

/-- Sufficient local test: fixing baptismRecordIdentified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismRegisterAnnotationDuty_blocked (marriageCelebrated : Bool) :
    baptismRegisterAnnotationDuty marriageCelebrated false = false := by
  cases marriageCelebrated <;> decide

/-- p2: Celebration pastor to notify baptism pastor. -/
def differentBaptismParishNotice (marriageCelebrated : Bool) (differentBaptismParish : Bool) : Bool :=
  (marriageCelebrated && differentBaptismParish)

/-- Sufficient local test: fixing differentBaptismParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem differentBaptismParishNotice_blocked (marriageCelebrated : Bool) :
    differentBaptismParishNotice marriageCelebrated false = false := by
  cases marriageCelebrated <;> decide

end CanonLaw.BookIV.Canon1122
