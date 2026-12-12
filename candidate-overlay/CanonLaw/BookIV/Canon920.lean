import Std

namespace CanonLaw.BookIV.Canon920

/- Canon 920: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: receive at least annually. -/
def annualCommunionDuty (initiatedInEucharist : Bool) : Bool :=
  initiatedInEucharist

/-- p2: Timing for annual obligation. -/
def annualCommunionTimingGate (easterSeason : Bool) (justCauseOtherTime : Bool) (withinYear : Bool) : Bool :=
  (easterSeason || (justCauseOtherTime && withinYear))

/-- Sufficient local test: fixing easterSeason = false, withinYear = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem annualCommunionTimingGate_blocked (justCauseOtherTime : Bool) :
    annualCommunionTimingGate false justCauseOtherTime false = false := by
  cases justCauseOtherTime <;> decide

/-- Sufficient local test: fixing easterSeason = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem annualCommunionTimingGate_sufficient (justCauseOtherTime : Bool) (withinYear : Bool) :
    annualCommunionTimingGate true justCauseOtherTime withinYear = true := by
  cases justCauseOtherTime <;> cases withinYear <;> decide

end CanonLaw.BookIV.Canon920
