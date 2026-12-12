import Std

namespace CanonLaw.BookIV.Canon1247

/- Canon 1247: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1244-1253_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ordinary duty, excuses/dispensations separate. -/
def massAttendanceDuty (faithful : Bool) (obligationDay : Bool) : Bool :=
  (faithful && obligationDay)

/-- Sufficient local test: fixing obligationDay = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem massAttendanceDuty_blocked (faithful : Bool) :
    massAttendanceDuty faithful false = false := by
  cases faithful <;> decide

/-- main: Separate duty from Mass attendance. -/
def hinderingWorkAbstentionDuty (holyDayObligation : Bool) (workHindersWorshipOrJoyOrRest : Bool) : Bool :=
  (holyDayObligation && workHindersWorshipOrJoyOrRest)

/-- Sufficient local test: fixing workHindersWorshipOrJoyOrRest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem hinderingWorkAbstentionDuty_blocked (holyDayObligation : Bool) :
    hinderingWorkAbstentionDuty holyDayObligation false = false := by
  cases holyDayObligation <;> decide

end CanonLaw.BookIV.Canon1247
