import Std

namespace CanonLaw.BookII.Canon235

/- Canon 235: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exceptional minimum four years, not general formation duration. -/
def majorSeminaryMinimumGate (bishopJudgesCircumstancesDemand : Bool) (years : Nat) : Bool :=
  (bishopJudgesCircumstancesDemand && (decide (years ≥ 4)))

/-- [p2] Entrust formation oversight to suitable priest. -/
def outsideSeminaryMentorDuty (diocesanBishop : Bool) (legitimateOutsideResidence : Bool) : Bool :=
  (diocesanBishop && legitimateOutsideResidence)

/-- Sufficient local test: fixing legitimateOutsideResidence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem outsideSeminaryMentorDuty_blocked (diocesanBishop : Bool) :
    outsideSeminaryMentorDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon235
