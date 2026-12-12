import Std

namespace CanonLaw.BookII.Canon399

/- Canon 399: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: one-time exception. -/
def reportMayBeOmitted (reportYear : Bool) (firstTwoYearsOverlap : Bool) (firstOccasion : Bool) : Bool :=
  (reportYear && firstTwoYearsOverlap && firstOccasion)

/-- Sufficient local test: fixing firstOccasion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reportMayBeOmitted_blocked (reportYear : Bool) (firstTwoYearsOverlap : Bool) :
    reportMayBeOmitted reportYear firstTwoYearsOverlap false = false := by
  cases reportYear <;> cases firstTwoYearsOverlap <;> decide

/-- [p1] Report to pope at specified interval and form, subject to §2. -/
def quinquennialReportDuty (diocesanBishop : Bool) (dueReportYear : Bool) (firstBienniumException : Bool) : Bool :=
  (diocesanBishop && dueReportYear && (!firstBienniumException))

/-- Sufficient local test: fixing firstBienniumException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem quinquennialReportDuty_blocked (diocesanBishop : Bool) (dueReportYear : Bool) :
    quinquennialReportDuty diocesanBishop dueReportYear true = false := by
  cases diocesanBishop <;> cases dueReportYear <;> decide

end CanonLaw.BookII.Canon399
