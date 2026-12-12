import Std

namespace CanonLaw.BookVII.Canon1463

/- Canon 1463: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: valid counterclaim deadline subject to time computation. -/
def counterclaimTimeGate (daysSinceJoinder : Nat) : Bool :=
  (decide (daysSinceJoinder ≤ 30))

/-- p2: Normally same grade; exceptions separate adjudication. -/
def counterclaimJointAdjudicationDefault (counterclaim : Bool) (necessarySeparate : Bool) (judgePrefersSeparate : Bool) : Bool :=
  (counterclaim && (!(necessarySeparate || judgePrefersSeparate)))

/-- Sufficient local test: fixing judgePrefersSeparate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem counterclaimJointAdjudicationDefault_blocked (counterclaim : Bool) (necessarySeparate : Bool) :
    counterclaimJointAdjudicationDefault counterclaim necessarySeparate true = false := by
  cases counterclaim <;> cases necessarySeparate <;> decide

end CanonLaw.BookVII.Canon1463
