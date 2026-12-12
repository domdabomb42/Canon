import Std

namespace CanonLaw.BookII.Canon402

/- Canon 402: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: status following accepted resignation. -/
def emeritusTitle (bishop : Bool) (resignationAccepted : Bool) : Bool :=
  (bishop && resignationAccepted)

/-- Sufficient local test: fixing resignationAccepted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem emeritusTitle_blocked (bishop : Bool) :
    emeritusTitle bishop false = false := by
  cases bishop <;> decide

/-- [p1] May remain in diocese, special provision excepted. -/
def emeritusResidencePermission (resignationAccepted : Bool) (desiresResidence : Bool) (specialApostolicProvisionOtherwise : Bool) : Bool :=
  (resignationAccepted && desiresResidence && (!specialApostolicProvisionOtherwise))

/-- Sufficient local test: fixing specialApostolicProvisionOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem emeritusResidencePermission_blocked (resignationAccepted : Bool) (desiresResidence : Bool) :
    emeritusResidencePermission resignationAccepted desiresResidence true = false := by
  cases resignationAccepted <;> cases desiresResidence <;> decide

/-- [p2] Conference ensures suitable support; former diocese has primary obligation. -/
def retiredBishopSupportDuty (conferenceOfBishops : Bool) (formerDiocese : Bool) : Bool :=
  (conferenceOfBishops && formerDiocese)

/-- Sufficient local test: fixing formerDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem retiredBishopSupportDuty_blocked (conferenceOfBishops : Bool) :
    retiredBishopSupportDuty conferenceOfBishops false = false := by
  cases conferenceOfBishops <;> decide

end CanonLaw.BookII.Canon402
