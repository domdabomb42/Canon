import Std

namespace CanonLaw.BookVII.Canon1698

/- Canon 1698: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: reserved grant; adjudication by See distinguished. -/
def dispensationGrantCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- p1: Reserved judgment differs from grant. -/
def nonconsummationFactJudgmentReserved (nonconsummationAndJustCauseJudgment : Bool) (apostolicSee : Bool) : Bool :=
  (nonconsummationAndJustCauseJudgment && apostolicSee)

/-- Sufficient local test: fixing apostolicSee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonconsummationFactJudgmentReserved_blocked (nonconsummationAndJustCauseJudgment : Bool) :
    nonconsummationFactJudgmentReserved nonconsummationAndJustCauseJudgment false = false := by
  cases nonconsummationAndJustCauseJudgment <;> decide

end CanonLaw.BookVII.Canon1698
