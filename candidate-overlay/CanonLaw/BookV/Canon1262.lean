import Std

namespace CanonLaw.BookV.Canon1262

/- Canon 1262: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Support under conference norms. -/
def supportDuty (faithful : Bool) (conferenceNormsApplicable : Bool) : Bool :=
  (faithful && conferenceNormsApplicable)

/-- Sufficient local test: fixing conferenceNormsApplicable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem supportDuty_blocked (faithful : Bool) :
    supportDuty faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookV.Canon1262
