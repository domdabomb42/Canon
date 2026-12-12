import Std

namespace CanonLaw.BookVI.Canon1359

/- Canon 1359: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- General remission covers penalty unless concealed in bad faith. -/
def generalRemissionCoverage (generalRemission : Bool) (notBadFaithConcealment : Bool) : Bool :=
  (generalRemission && notBadFaithConcealment)

/-- Sufficient local test: fixing notBadFaithConcealment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalRemissionCoverage_blocked (generalRemission : Bool) :
    generalRemissionCoverage generalRemission false = false := by
  cases generalRemission <;> decide

/-- Specific remission covers expressed penalties only. -/
def specificRemissionCoverage (specificRemission : Bool) (penaltyExpressed : Bool) : Bool :=
  (specificRemission && penaltyExpressed)

/-- Sufficient local test: fixing penaltyExpressed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specificRemissionCoverage_blocked (specificRemission : Bool) :
    specificRemissionCoverage specificRemission false = false := by
  cases specificRemission <;> decide

end CanonLaw.BookVI.Canon1359
