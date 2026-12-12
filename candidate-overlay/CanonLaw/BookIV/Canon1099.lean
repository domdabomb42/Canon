import Std

namespace CanonLaw.BookIV.Canon1099

/- Canon 1099: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Such error vitiates consent only when determines will. -/
def errorConsentImpact (errorAboutUnityIndissolubilityOrSacrament : Bool) (determinesWill : Bool) : Bool :=
  (errorAboutUnityIndissolubilityOrSacrament && determinesWill)

/-- Sufficient local test: fixing determinesWill = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem errorConsentImpact_blocked (errorAboutUnityIndissolubilityOrSacrament : Bool) :
    errorConsentImpact errorAboutUnityIndissolubilityOrSacrament false = false := by
  cases errorAboutUnityIndissolubilityOrSacrament <;> decide

end CanonLaw.BookIV.Canon1099
