import Std

namespace CanonLaw.BookII.Canon334

/- Canon 334: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Delegated assistance within lawful mandate. -/
def assistanceMandate (entrustedFunction : Bool) (actsInPapalName : Bool) (actsByPapalAuthority : Bool) : Bool :=
  (entrustedFunction && actsInPapalName && actsByPapalAuthority)

/-- Sufficient local test: fixing actsByPapalAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem assistanceMandate_blocked (entrustedFunction : Bool) (actsInPapalName : Bool) :
    assistanceMandate entrustedFunction actsInPapalName false = false := by
  cases entrustedFunction <;> cases actsInPapalName <;> decide

end CanonLaw.BookII.Canon334
