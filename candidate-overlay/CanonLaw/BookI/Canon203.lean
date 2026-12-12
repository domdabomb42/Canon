import Std

namespace CanonLaw.BookI.Canon203

/- Canon 203: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann200-203_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default exclusion of first day; express inclusion classified. -/
def includeInitialDay (beginsAtStartOfDay : Bool) (expressOtherwise : Bool) : Bool :=
  (beginsAtStartOfDay || expressOtherwise)

/-- Sufficient local test: fixing expressOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem includeInitialDay_sufficient (beginsAtStartOfDay : Bool) :
    includeInitialDay beginsAtStartOfDay true = true := by
  cases beginsAtStartOfDay <;> decide

/-- §2: default inclusion of final day; calendar endpoint computation separate. -/
def includeFinalDay (contraryEstablished : Bool) : Bool :=
  (!contraryEstablished)

/-- §2: final day end of month when corresponding day missing; actual calendar arithmetic separate. -/
def missingCorrespondingDayMonthEnd (monthsOrYears : Bool) (correspondingDayMissing : Bool) : Bool :=
  (monthsOrYears && correspondingDayMissing)

/-- Sufficient local test: fixing correspondingDayMissing = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missingCorrespondingDayMonthEnd_blocked (monthsOrYears : Bool) :
    missingCorrespondingDayMonthEnd monthsOrYears false = false := by
  cases monthsOrYears <;> decide

end CanonLaw.BookI.Canon203
