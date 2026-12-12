import Std

namespace CanonLaw.BookII.Canon464

/- Canon 464: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No substitute proxy; notification duty. -/
def proxyForbidden (synodMember : Bool) (legitimatelyImpeded : Bool) : Bool :=
  (synodMember && legitimatelyImpeded)

/-- Sufficient local test: fixing legitimatelyImpeded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proxyForbidden_blocked (synodMember : Bool) :
    proxyForbidden synodMember false = false := by
  cases synodMember <;> decide

/-- [main] Notify diocesan bishop; no proxy allowed. -/
def impededSynodMemberNoticeDuty (synodMember : Bool) (legitimateImpediment : Bool) : Bool :=
  (synodMember && legitimateImpediment)

/-- Sufficient local test: fixing legitimateImpediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem impededSynodMemberNoticeDuty_blocked (synodMember : Bool) :
    impededSynodMemberNoticeDuty synodMember false = false := by
  cases synodMember <;> decide

end CanonLaw.BookII.Canon464
