import Std

namespace CanonLaw.BookVII.Canon1732

/- Canon 1732: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Scope of recourse rules. -/
def administrativeRecourseScope (singularAdministrativeAct : Bool) (externalForum : Bool) (outsideTrial : Bool) (issuedByPopeOrCouncil : Bool) : Bool :=
  (singularAdministrativeAct && externalForum && outsideTrial && (!issuedByPopeOrCouncil))

/-- Sufficient local test: fixing issuedByPopeOrCouncil = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administrativeRecourseScope_blocked (singularAdministrativeAct : Bool) (externalForum : Bool) (outsideTrial : Bool) :
    administrativeRecourseScope singularAdministrativeAct externalForum outsideTrial true = false := by
  cases singularAdministrativeAct <;> cases externalForum <;> cases outsideTrial <;> decide

end CanonLaw.BookVII.Canon1732
