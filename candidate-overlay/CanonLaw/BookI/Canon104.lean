import Std

namespace CanonLaw.BookI.Canon104

/- Canon 104: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Common domicile or quasi-domicile obligation; does not automatically establish factual home. -/
def commonHomeDuty (spouses : Bool) (legitimateSeparation : Bool) (otherJustCause : Bool) : Bool :=
  (spouses && (!(legitimateSeparation || otherJustCause)))

/-- Sufficient local test: fixing otherJustCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem commonHomeDuty_blocked (spouses : Bool) (legitimateSeparation : Bool) :
    commonHomeDuty spouses legitimateSeparation true = false := by
  cases spouses <;> cases legitimateSeparation <;> decide

/-- Exception permission for own home; acquisition rules still relevant. -/
def separateHomePermission (spouses : Bool) (legitimateSeparation : Bool) (otherJustCause : Bool) : Bool :=
  (spouses && (legitimateSeparation || otherJustCause))

/-- Sufficient local test: fixing spouses = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separateHomePermission_blocked (legitimateSeparation : Bool) (otherJustCause : Bool) :
    separateHomePermission false legitimateSeparation otherJustCause = false := by
  cases legitimateSeparation <;> cases otherJustCause <;> decide

/-- Sufficient local test: fixing spouses = true, otherJustCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separateHomePermission_sufficient (legitimateSeparation : Bool) :
    separateHomePermission true legitimateSeparation true = true := by
  cases legitimateSeparation <;> decide

end CanonLaw.BookI.Canon104
