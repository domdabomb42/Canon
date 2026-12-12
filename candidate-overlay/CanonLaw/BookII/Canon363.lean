import Std

namespace CanonLaw.BookII.Canon363

/- Canon 363: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: representative capacity. -/
def missionRepresentation (appointedPontificalDelegateOrObserver : Bool) (internationalMeeting : Bool) : Bool :=
  (appointedPontificalDelegateOrObserver && internationalMeeting)

/-- Sufficient local test: fixing internationalMeeting = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionRepresentation_blocked (appointedPontificalDelegateOrObserver : Bool) :
    missionRepresentation appointedPontificalDelegateOrObserver false = false := by
  cases appointedPontificalDelegateOrObserver <;> decide

/-- [p1] Stable representation of Roman Pontiff at assigned churches or civil authorities. -/
def legateStableRepresentationDuty (papalLegate : Bool) (sentToChurchOrState : Bool) : Bool :=
  (papalLegate && sentToChurchOrState)

/-- Sufficient local test: fixing sentToChurchOrState = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateStableRepresentationDuty_blocked (papalLegate : Bool) :
    legateStableRepresentationDuty papalLegate false = false := by
  cases papalLegate <;> decide

end CanonLaw.BookII.Canon363
