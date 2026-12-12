import Std

namespace CanonLaw.BookVII.Canon1495

/- Canon 1495: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Same judge even otherwise relatively incompetent. -/
def counterclaimSameJudgeDuty (counterclaim : Bool) : Bool :=
  counterclaim

/-- Relative incompetence or limited delegation no bar; 1406 absolute bar retained. -/
def counterclaimOriginalJudgeDespiteRelativeDefect (counterclaim : Bool) (originalJudge : Bool) (absoluteCompetence : Bool) : Bool :=
  (counterclaim && originalJudge && absoluteCompetence)

/-- Sufficient local test: fixing absoluteCompetence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem counterclaimOriginalJudgeDespiteRelativeDefect_blocked (counterclaim : Bool) (originalJudge : Bool) :
    counterclaimOriginalJudgeDespiteRelativeDefect counterclaim originalJudge false = false := by
  cases counterclaim <;> cases originalJudge <;> decide

end CanonLaw.BookVII.Canon1495
