import Std

namespace CanonLaw.BookII.Canon430

/- Canon 430: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: end by successor possession. -/
def officeCeases (diocesanAdministrator : Bool) (newBishopPossessed : Bool) : Bool :=
  (diocesanAdministrator && newBishopPossessed)

/-- Sufficient local test: fixing newBishopPossessed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeCeases_blocked (diocesanAdministrator : Bool) :
    officeCeases diocesanAdministrator false = false := by
  cases diocesanAdministrator <;> decide

/-- [p2] Removal reserved to Holy See. -/
def administratorRemovalCompetence (holySee : Bool) : Bool :=
  holySee

/-- [p2] No acceptance needed. -/
def administratorResignationGate (authenticForm : Bool) (presentedToElectingCollege : Bool) : Bool :=
  (authenticForm && presentedToElectingCollege)

/-- Sufficient local test: fixing presentedToElectingCollege = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorResignationGate_blocked (authenticForm : Bool) :
    administratorResignationGate authenticForm false = false := by
  cases authenticForm <;> decide

/-- [p2] New election under c.421. -/
def administratorReplacementDuty (administratorRemovedOrResignedOrDied : Bool) : Bool :=
  administratorRemovedOrResignedOrDied

end CanonLaw.BookII.Canon430
