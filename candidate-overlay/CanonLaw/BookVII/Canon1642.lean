import Std

namespace CanonLaw.BookVII.Canon1642

/- Canon 1642: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: prevents new introduction, ex officio possible. -/
def resJudicataException (sameCase : Bool) (resJudicata : Bool) : Bool :=
  (sameCase && resJudicata)

/-- Sufficient local test: fixing resJudicata = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem resJudicataException_blocked (sameCase : Bool) :
    resJudicataException sameCase false = false := by
  cases sameCase <;> decide

/-- p2: Rights between parties, execution action and finality exception. -/
def finalSentenceExecutionAndException (resJudicata : Bool) : Bool :=
  resJudicata

/-- p1: Stability and direct challenge bar, subject to 1645 §1 and 1643. -/
def resIudicataDirectChallengeBar (resIudicata : Bool) (restitutioRoute : Bool) : Bool :=
  (resIudicata && (!restitutioRoute))

/-- Sufficient local test: fixing restitutioRoute = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem resIudicataDirectChallengeBar_blocked (resIudicata : Bool) :
    resIudicataDirectChallengeBar resIudicata true = false := by
  cases resIudicata <;> decide

end CanonLaw.BookVII.Canon1642
