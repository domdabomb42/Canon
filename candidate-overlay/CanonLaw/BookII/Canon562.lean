import Std

namespace CanonLaw.BookII.Canon562

/- Canon 562: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty respecting statutes and acquired rights. -/
def churchCareDuty (rector : Bool) (entrustedChurch : Bool) : Bool :=
  (rector && entrustedChurch)

/-- Sufficient local test: fixing entrustedChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchCareDuty_blocked (rector : Bool) :
    churchCareDuty rector false = false := by
  cases rector <;> decide

end CanonLaw.BookII.Canon562
