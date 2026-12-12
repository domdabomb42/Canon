import Std

namespace CanonLaw.BookI.Canon202

/- Canon 202: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann200-203_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1–2: month/year calendar computation where continuous or stipulated. -/
def calendarRequired (continuous : Bool) (expresslyCalendar : Bool) : Bool :=
  (continuous || expresslyCalendar)

/-- Sufficient local test: fixing expresslyCalendar = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem calendarRequired_sufficient (continuous : Bool) :
    calendarRequired continuous true = true := by
  cases continuous <;> decide

/-- §1: default day 24 continuous hours; ordinary midnight start separate. -/
def ordinaryDayHours (hours : Nat) (expressDifferent : Bool) : Bool :=
  ((decide (hours = 24)) && (!expressDifferent))

/-- §1: week seven days. -/
def ordinaryWeekDays (days : Nat) : Bool :=
  (decide (days = 7))

/-- §1–2: non-calendar month 30 days; continuous month always calendar. -/
def ordinaryNoncalendarMonthDays (days : Nat) (continuous : Bool) (calendarSpecified : Bool) : Bool :=
  ((decide (days = 30)) && (!(continuous || calendarSpecified)))

/-- §1–2: non-calendar year 365 days; continuous year always calendar. -/
def ordinaryNoncalendarYearDays (days : Nat) (continuous : Bool) (calendarSpecified : Bool) : Bool :=
  ((decide (days = 365)) && (!(continuous || calendarSpecified)))

/-- §1: day begins midnight absent express alternative. -/
def midnightStartDefault (expressOtherStart : Bool) : Bool :=
  (!expressOtherStart)

end CanonLaw.BookI.Canon202
