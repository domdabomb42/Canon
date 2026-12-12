import Std

namespace CanonLaw.BookI.Canon64

/- Canon 64: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Validity barrier after Curial refusal; reserved internal-forum exception. -/
def grantInvalid (priorCurialDenial : Bool) (otherDicasteryOrBelowPope : Bool) (originalAssent : Bool) (penitentiaryInternalForum : Bool) : Bool :=
  (priorCurialDenial && otherDicasteryOrBelowPope && (!originalAssent) && (!penitentiaryInternalForum))

/-- Sufficient local test: fixing penitentiaryInternalForum = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem grantInvalid_blocked (priorCurialDenial : Bool) (otherDicasteryOrBelowPope : Bool) (originalAssent : Bool) :
    grantInvalid priorCurialDenial otherDicasteryOrBelowPope originalAssent true = false := by
  cases priorCurialDenial <;> cases otherDicasteryOrBelowPope <;> cases originalAssent <;> decide

end CanonLaw.BookI.Canon64
