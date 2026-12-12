import Std

namespace CanonLaw.BookI.Canon183

/- Canon 183: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: accepted admitted postulation gives full office. -/
def fullOffice (admitted : Bool) (accepted : Bool) : Bool :=
  (admitted && accepted)

/-- Sufficient local test: fixing accepted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fullOffice_blocked (admitted : Bool) :
    fullOffice admitted false = false := by
  cases admitted <;> decide

/-- §1: right of electing reverts to group. -/
def electoralRightReverts (competentAuthorityDidNotAdmit : Bool) : Bool :=
  competentAuthorityDidNotAdmit

/-- §2: notify postulated person; response under c.177 §1. -/
def admissionNotificationDuty (postulationAdmitted : Bool) : Bool :=
  postulationAdmitted

end CanonLaw.BookI.Canon183
