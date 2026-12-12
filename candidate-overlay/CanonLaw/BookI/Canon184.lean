import Std

namespace CanonLaw.BookI.Canon184

/- Canon 184: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: grounds, not actual effectiveness; c.186 and other rules apply. -/
def lossGround (termElapsed : Bool) (ageReached : Bool) (resignation : Bool) (transfer : Bool) (removal : Bool) (privation : Bool) : Bool :=
  (termElapsed || ageReached || resignation || transfer || removal || privation)

/-- Sufficient local test: fixing privation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lossGround_sufficient (termElapsed : Bool) (ageReached : Bool) (resignation : Bool) (transfer : Bool) (removal : Bool) :
    lossGround termElapsed ageReached resignation transfer removal true = true := by
  cases termElapsed <;> cases ageReached <;> cases resignation <;> cases transfer <;> cases removal <;> decide

/-- §2: grantor authority expiry alone not loss. -/
def grantorExpiryNoOfficeLoss (grantorAuthorityExpired : Bool) (lawOtherwise : Bool) : Bool :=
  (grantorAuthorityExpired && (!lawOtherwise))

/-- Sufficient local test: fixing lawOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem grantorExpiryNoOfficeLoss_blocked (grantorAuthorityExpired : Bool) :
    grantorExpiryNoOfficeLoss grantorAuthorityExpired true = false := by
  cases grantorAuthorityExpired <;> decide

/-- §3: notify all with provision rights as soon as possible. -/
def lossNoticeDuty (officeLossEffective : Bool) : Bool :=
  officeLossEffective

end CanonLaw.BookI.Canon184
