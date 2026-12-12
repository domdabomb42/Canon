import Std

namespace CanonLaw.BookII.Canon250

/- Canon 250: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Minimum six-year total and two/four full-year allocations as classified curriculum periods. -/
def studyDurationGate (totalYears : Nat) (philosophyYears : Nat) (theologyYears : Nat) : Bool :=
  ((decide (totalYears ≥ 6)) && (decide (philosophyYears = 2)) && (decide (theologyYears = 4)))

/-- Study sequence can be concurrent when prescribed formation program permits. -/
def conjointStudiesRoute (seminaryStudies : Bool) (programAllowsConjoint : Bool) : Bool :=
  (seminaryStudies && programAllowsConjoint)

/-- Sufficient local test: fixing programAllowsConjoint = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conjointStudiesRoute_blocked (seminaryStudies : Bool) :
    conjointStudiesRoute seminaryStudies false = false := by
  cases seminaryStudies <;> decide

end CanonLaw.BookII.Canon250
