import Std

namespace CanonLaw.BookI.Canon105

/- Canon 105: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: derivative domicile and quasi-domicile; typed home inheritance below. -/
def guardianHomeRetained (minor : Bool) (subjectToAuthority : Bool) : Bool :=
  (minor && subjectToAuthority)

/-- Sufficient local test: fixing subjectToAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem guardianHomeRetained_blocked (minor : Bool) :
    guardianHomeRetained minor false = false := by
  cases minor <;> decide

/-- §1: noninfant minor may acquire own quasi; acquisition separate. -/
def ownQuasiPermitted (minor : Bool) (infant : Bool) : Bool :=
  (minor && (!infant))

/-- Sufficient local test: fixing infant = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownQuasiPermitted_blocked (minor : Bool) :
    ownQuasiPermitted minor true = false := by
  cases minor <;> decide

/-- §1: emancipated minor may acquire own domicile. -/
def ownDomicilePermitted (minor : Bool) (civilEmancipationLegitimate : Bool) : Bool :=
  (minor && civilEmancipationLegitimate)

/-- Sufficient local test: fixing civilEmancipationLegitimate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownDomicilePermitted_blocked (minor : Bool) :
    ownDomicilePermitted minor false = false := by
  cases minor <;> decide

/-- §2: derivative home of guardian/curator. -/
def guardianHomeAssigned (legitimateGuardianship : Bool) (otherThanMinority : Bool) : Bool :=
  (legitimateGuardianship && otherThanMinority)

/-- Sufficient local test: fixing otherThanMinority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem guardianHomeAssigned_blocked (legitimateGuardianship : Bool) :
    guardianHomeAssigned legitimateGuardianship false = false := by
  cases legitimateGuardianship <;> decide

end CanonLaw.BookI.Canon105
