import Std

namespace CanonLaw.BookI.Canon161

/- Canon 161: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default single retry within month. -/
def secondCandidateGate (firstUnsuitable : Bool) (alreadyRetried : Bool) (lawOtherwise : Bool) (withinMonth : Bool) : Bool :=
  (firstUnsuitable && (!alreadyRetried) && (!lawOtherwise) && withinMonth)

/-- Sufficient local test: fixing withinMonth = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secondCandidateGate_blocked (firstUnsuitable : Bool) (alreadyRetried : Bool) (lawOtherwise : Bool) :
    secondCandidateGate firstUnsuitable alreadyRetried lawOtherwise false = false := by
  cases firstUnsuitable <;> cases alreadyRetried <;> cases lawOtherwise <;> decide

/-- §2: re-exercise right within month from notice. -/
def retryAfterDeathOrRenunciation (presentationRight : Bool) (beforeInstallation : Bool) (deathOrRenunciation : Bool) (notifiedWithinMonth : Bool) : Bool :=
  (presentationRight && beforeInstallation && deathOrRenunciation && notifiedWithinMonth)

/-- Sufficient local test: fixing notifiedWithinMonth = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem retryAfterDeathOrRenunciation_blocked (presentationRight : Bool) (beforeInstallation : Bool) (deathOrRenunciation : Bool) :
    retryAfterDeathOrRenunciation presentationRight beforeInstallation deathOrRenunciation false = false := by
  cases presentationRight <;> cases beforeInstallation <;> cases deathOrRenunciation <;> decide

end CanonLaw.BookI.Canon161
