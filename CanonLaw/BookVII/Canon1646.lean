import Std

namespace CanonLaw.BookVII.Canon1646

/- Canon 1646: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: first three grounds, respective judge and statutory trigger separate. -/
def ordinaryRestitutioTimeGate (monthsFromGroundAwareness : Nat) : Bool :=
  (decide (monthsFromGroundAwareness ≤ 3))

/-- p2: Clock origin differs for later notice of prior decision. -/
def appellateRestitutionTimeliness (ground4or5 : Bool) (monthsFromApplicableNotice : Nat) : Bool :=
  (ground4or5 && (decide (monthsFromApplicableNotice ≤ 3)))

/-- p3: Statutory clock does not run while minor. -/
def restitutionClockSuspendedForMinor (injuredPersonMinor : Bool) : Bool :=
  injuredPersonMinor

/-- First three grounds and correct forum/time anchor, minor suspension §3. -/
def firstThreeRestitutioForumGate (firstThreeGrounds : Bool) (originalJudge : Bool) (monthsFromAwareness : Nat) : Bool :=
  (firstThreeGrounds && originalJudge && (decide (monthsFromAwareness ≤ 3)))

end CanonLaw.BookVII.Canon1646
