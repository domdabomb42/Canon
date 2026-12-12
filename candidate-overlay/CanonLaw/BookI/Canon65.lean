import Std

namespace CanonLaw.BookI.Canon65

/- Canon 65: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: petition restriction, not by itself invalidity. -/
def petitionForbidden (ownOrdinaryDenied : Bool) (otherOrdinary : Bool) (denialMentioned : Bool) : Bool :=
  (ownOrdinaryDenied && otherOrdinary && (!denialMentioned))

/-- Sufficient local test: fixing denialMentioned = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem petitionForbidden_blocked (ownOrdinaryDenied : Bool) (otherOrdinary : Bool) :
    petitionForbidden ownOrdinaryDenied otherOrdinary true = false := by
  cases ownOrdinaryDenied <;> cases otherOrdinary <;> decide

/-- §1: reasons must be obtained before granting. -/
def grantForbidden (ownOrdinaryDenied : Bool) (otherOrdinary : Bool) (reasonsObtained : Bool) : Bool :=
  (ownOrdinaryDenied && otherOrdinary && (!reasonsObtained))

/-- Sufficient local test: fixing reasonsObtained = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem grantForbidden_blocked (ownOrdinaryDenied : Bool) (otherOrdinary : Bool) :
    grantForbidden ownOrdinaryDenied otherOrdinary true = false := by
  cases ownOrdinaryDenied <;> cases otherOrdinary <;> decide

/-- §2: reasons do not cure lack of authority. -/
def sameBishopVicarInvalid (vicarDenied : Bool) (otherVicarSameBishop : Bool) : Bool :=
  (vicarDenied && otherVicarSameBishop)

/-- Sufficient local test: fixing otherVicarSameBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sameBishopVicarInvalid_blocked (vicarDenied : Bool) :
    sameBishopVicarInvalid vicarDenied false = false := by
  cases vicarDenied <;> decide

/-- §3: bishop grant after undisclosed vicar denial. -/
def bishopGrantInvalid (vicarDenied : Bool) (diocesanBishopGrants : Bool) (denialMentioned : Bool) : Bool :=
  (vicarDenied && diocesanBishopGrants && (!denialMentioned))

/-- Sufficient local test: fixing denialMentioned = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopGrantInvalid_blocked (vicarDenied : Bool) (diocesanBishopGrants : Bool) :
    bishopGrantInvalid vicarDenied diocesanBishopGrants true = false := by
  cases vicarDenied <;> cases diocesanBishopGrants <;> decide

/-- §3: bishop consent needed even when denial disclosed. -/
def vicarGrantInvalid (bishopDenied : Bool) (hisVicarGrants : Bool) (bishopConsents : Bool) : Bool :=
  (bishopDenied && hisVicarGrants && (!bishopConsents))

/-- Sufficient local test: fixing bishopConsents = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarGrantInvalid_blocked (bishopDenied : Bool) (hisVicarGrants : Bool) :
    vicarGrantInvalid bishopDenied hisVicarGrants true = false := by
  cases bishopDenied <;> cases hisVicarGrants <;> decide

/-- §1: duty to obtain prior reasons before granting. -/
def priorReasonDuty (ownOrdinaryDenied : Bool) (disclosedDenial : Bool) (anotherOrdinary : Bool) : Bool :=
  (ownOrdinaryDenied && disclosedDenial && anotherOrdinary)

/-- Sufficient local test: fixing anotherOrdinary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorReasonDuty_blocked (ownOrdinaryDenied : Bool) (disclosedDenial : Bool) :
    priorReasonDuty ownOrdinaryDenied disclosedDenial false = false := by
  cases ownOrdinaryDenied <;> cases disclosedDenial <;> decide

end CanonLaw.BookI.Canon65
