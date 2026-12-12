import Std

namespace CanonLaw.BookII.Canon492

/- Canon 492: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: minimum finance council size. -/
def councilSizeGate (members : Nat) : Bool :=
  (decide (members ≥ 3))

/-- §3: relative exclusion. -/
def financeKinshipExclusion (bloodOrAffinity : Bool) (degree : Nat) : Bool :=
  (bloodOrAffinity && (decide (degree ≤ 4)))

/-- [p2] Renewable five-year terms, no fixed renewal cap here. -/
def financeCouncilTermRenewalGate (financeCouncilMember : Bool) (completedFiveYearTerm : Bool) : Bool :=
  (financeCouncilMember && completedFiveYearTerm)

/-- Sufficient local test: fixing completedFiveYearTerm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem financeCouncilTermRenewalGate_blocked (financeCouncilMember : Bool) :
    financeCouncilTermRenewalGate financeCouncilMember false = false := by
  cases financeCouncilMember <;> decide

end CanonLaw.BookII.Canon492
