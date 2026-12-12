import Std

namespace CanonLaw.BookI.Canon149

/- Canon 149: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: invalidity for lacking quality expressly required for validity. -/
def qualityInvalidity (lacksRequiredQuality : Bool) (expresslyForValidity : Bool) : Bool :=
  (lacksRequiredQuality && expresslyForValidity)

/-- Sufficient local test: fixing expresslyForValidity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem qualityInvalidity_blocked (lacksRequiredQuality : Bool) :
    qualityInvalidity lacksRequiredQuality false = false := by
  cases lacksRequiredQuality <;> decide

/-- §3: simoniacal provision invalid. -/
def simonyInvalidity (simony : Bool) : Bool :=
  simony

/-- §1: communion and qualities required by applicable law/foundation. -/
def promotionEligibility (churchCommunion : Bool) (suitable : Bool) : Bool :=
  (churchCommunion && suitable)

/-- Sufficient local test: fixing suitable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promotionEligibility_blocked (churchCommunion : Bool) :
    promotionEligibility churchCommunion false = false := by
  cases churchCommunion <;> decide

/-- §2: lack of quality alone not invalidating absent express validity condition; rescission by competent decree/tribunal possible. -/
def qualityDefectRescindable (lacksRequiredQuality : Bool) (expressValidityRequirement : Bool) : Bool :=
  (lacksRequiredQuality && (!expressValidityRequirement))

/-- Sufficient local test: fixing expressValidityRequirement = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem qualityDefectRescindable_blocked (lacksRequiredQuality : Bool) :
    qualityDefectRescindable lacksRequiredQuality true = false := by
  cases lacksRequiredQuality <;> decide

end CanonLaw.BookI.Canon149
