import Std

namespace CanonLaw.BookIV.Canon1038

/- Canon 1038: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Refusal alone not grounds to prohibit exercise. -/
def deaconRefusalProtection (refusesPresbyterate : Bool) (noCanonicalImpediment : Bool) (noOtherGraveCause : Bool) : Bool :=
  (refusesPresbyterate && noCanonicalImpediment && noOtherGraveCause)

/-- Sufficient local test: fixing noOtherGraveCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deaconRefusalProtection_blocked (refusesPresbyterate : Bool) (noCanonicalImpediment : Bool) :
    deaconRefusalProtection refusesPresbyterate noCanonicalImpediment false = false := by
  cases refusesPresbyterate <;> cases noCanonicalImpediment <;> decide

end CanonLaw.BookIV.Canon1038
