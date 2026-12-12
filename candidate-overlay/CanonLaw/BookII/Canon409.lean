import Std

namespace CanonLaw.BookII.Canon409

/- Canon 409: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: succession at vacancy. -/
def automaticSuccession (coadjutor : Bool) (legitimatePossession : Bool) (seeVacant : Bool) : Bool :=
  (coadjutor && legitimatePossession && seeVacant)

/-- Sufficient local test: fixing seeVacant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem automaticSuccession_blocked (coadjutor : Bool) (legitimatePossession : Bool) :
    automaticSuccession coadjutor legitimatePossession false = false := by
  cases coadjutor <;> cases legitimatePossession <;> decide

/-- [p2] Retain previous vicar powers under administrator authority if not administrator. -/
def vacantSeeAuxiliaryPowerContinuation (auxiliary : Bool) (seeVacant : Bool) (noContraryCompetentProvision : Bool) : Bool :=
  (auxiliary && seeVacant && noContraryCompetentProvision)

/-- Sufficient local test: fixing noContraryCompetentProvision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacantSeeAuxiliaryPowerContinuation_blocked (auxiliary : Bool) (seeVacant : Bool) :
    vacantSeeAuxiliaryPowerContinuation auxiliary seeVacant false = false := by
  cases auxiliary <;> cases seeVacant <;> decide

end CanonLaw.BookII.Canon409
