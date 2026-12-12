import Std

namespace CanonLaw.BookII.Canon624

/- Canon 624: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default definite term. -/
def fixedTermDefault (superior : Bool) (eligibleConstitutionException : Bool) : Bool :=
  (superior && (!eligibleConstitutionException))

/-- Sufficient local test: fixing eligibleConstitutionException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fixedTermDefault_blocked (superior : Bool) :
    fixedTermDefault superior true = false := by
  cases superior <;> decide

/-- [p2] Proper law prevents unduly prolonged uninterrupted governance. -/
def fixedTermRotationNormDuty (institute : Bool) (fixedTermSuperior : Bool) : Bool :=
  (institute && fixedTermSuperior)

/-- Sufficient local test: fixing fixedTermSuperior = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fixedTermRotationNormDuty_blocked (institute : Bool) :
    fixedTermRotationNormDuty institute false = false := by
  cases institute <;> decide

/-- [p3] Removal or transfer during term under proper law. -/
def superiorRemovalTransferGate (superior : Bool) (groundsEstablishedByProperLaw : Bool) (properLawObserved : Bool) : Bool :=
  (superior && groundsEstablishedByProperLaw && properLawObserved)

/-- Sufficient local test: fixing properLawObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem superiorRemovalTransferGate_blocked (superior : Bool) (groundsEstablishedByProperLaw : Bool) :
    superiorRemovalTransferGate superior groundsEstablishedByProperLaw false = false := by
  cases superior <;> cases groundsEstablishedByProperLaw <;> decide

end CanonLaw.BookII.Canon624
