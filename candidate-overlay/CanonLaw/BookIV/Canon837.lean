import Std

namespace CanonLaw.BookIV.Canon837

/- Canon 837: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: preference for common celebration and participation. -/
def commonCelebrationPreference (riteAllowsCommunity : Bool) (participationPossible : Bool) : Bool :=
  (riteAllowsCommunity && participationPossible)

/-- Sufficient local test: fixing participationPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem commonCelebrationPreference_blocked (riteAllowsCommunity : Bool) :
    commonCelebrationPreference riteAllowsCommunity false = false := by
  cases riteAllowsCommunity <;> decide

/-- §1: ecclesial rather than private character; effects on persons vary. -/
def liturgicalCorporateCharacter (liturgicalAction : Bool) : Bool :=
  liturgicalAction

end CanonLaw.BookIV.Canon837
