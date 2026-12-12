import Std

namespace CanonLaw.BookV.Canon1291

/- Canon 1291: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Valid alienation requires competent permission. -/
def alienationPermissionRequired (publicJuridicPerson : Bool) (stablePatrimony : Bool) (valueAboveThreshold : Bool) : Bool :=
  (publicJuridicPerson && stablePatrimony && valueAboveThreshold)

/-- Sufficient local test: fixing valueAboveThreshold = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alienationPermissionRequired_blocked (publicJuridicPerson : Bool) (stablePatrimony : Bool) :
    alienationPermissionRequired publicJuridicPerson stablePatrimony false = false := by
  cases publicJuridicPerson <;> cases stablePatrimony <;> decide

end CanonLaw.BookV.Canon1291
