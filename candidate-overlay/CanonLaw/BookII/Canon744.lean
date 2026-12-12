import Std

namespace CanonLaw.BookII.Canon744

/- Canon 744: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: permission and temporary suspension. -/
def societyTransferGate (definitivelyIncorporated : Bool) (transferToAnotherSociety : Bool) (supremeModerator : Bool) (councilConsent : Bool) : Bool :=
  (definitivelyIncorporated && transferToAnotherSociety && supremeModerator && councilConsent)

/-- Sufficient local test: fixing councilConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem societyTransferGate_blocked (definitivelyIncorporated : Bool) (transferToAnotherSociety : Bool) (supremeModerator : Bool) :
    societyTransferGate definitivelyIncorporated transferToAnotherSociety supremeModerator false = false := by
  cases definitivelyIncorporated <;> cases transferToAnotherSociety <;> cases supremeModerator <;> decide

/-- [p2] Permission reserved to Holy See. -/
def societyInstituteCrossTransferGate (transferBetweenSocietyAndInstitute : Bool) (holySeePermission : Bool) (mandatesObserved : Bool) : Bool :=
  (transferBetweenSocietyAndInstitute && holySeePermission && mandatesObserved)

/-- Sufficient local test: fixing mandatesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem societyInstituteCrossTransferGate_blocked (transferBetweenSocietyAndInstitute : Bool) (holySeePermission : Bool) :
    societyInstituteCrossTransferGate transferBetweenSocietyAndInstitute holySeePermission false = false := by
  cases transferBetweenSocietyAndInstitute <;> cases holySeePermission <;> decide

end CanonLaw.BookII.Canon744
