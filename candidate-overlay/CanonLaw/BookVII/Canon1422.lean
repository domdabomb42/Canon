import Std

namespace CanonLaw.BookVII.Canon1422

/- Canon 1422: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Removal requires legitimate grave cause. -/
def judgeRemovalGate (legitimateCause : Bool) (graveCause : Bool) : Bool :=
  (legitimateCause && graveCause)

/-- Sufficient local test: fixing graveCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judgeRemovalGate_blocked (legitimateCause : Bool) :
    judgeRemovalGate legitimateCause false = false := by
  cases legitimateCause <;> decide

/-- Appointment for definite period, subject to 1420 §5. -/
def definiteJudicialTermDuty (judicialVicar : Bool) (adjutantVicar : Bool) (otherJudge : Bool) : Bool :=
  (judicialVicar || adjutantVicar || otherJudge)

/-- Sufficient local test: fixing otherJudge = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem definiteJudicialTermDuty_sufficient (judicialVicar : Bool) (adjutantVicar : Bool) :
    definiteJudicialTermDuty judicialVicar adjutantVicar true = true := by
  cases judicialVicar <;> cases adjutantVicar <;> decide

end CanonLaw.BookVII.Canon1422
