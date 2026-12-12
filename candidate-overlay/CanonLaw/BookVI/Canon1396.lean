import Std

namespace CanonLaw.BookVI.Canon1396

/- Canon 1396: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Just penalty ground; warning before deprivation. -/
def residenceViolationOffenceGround (boundToResidenceByOffice : Bool) (graveViolation : Bool) : Bool :=
  (boundToResidenceByOffice && graveViolation)

/-- Sufficient local test: fixing graveViolation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residenceViolationOffenceGround_blocked (boundToResidenceByOffice : Bool) :
    residenceViolationOffenceGround boundToResidenceByOffice false = false := by
  cases boundToResidenceByOffice <;> decide

/-- Deprivation is possible after warning; not automatic. -/
def residenceDeprivationGate (graveOfficeResidenceViolation : Bool) (warned : Bool) : Bool :=
  (graveOfficeResidenceViolation && warned)

/-- Sufficient local test: fixing warned = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residenceDeprivationGate_blocked (graveOfficeResidenceViolation : Bool) :
    residenceDeprivationGate graveOfficeResidenceViolation false = false := by
  cases graveOfficeResidenceViolation <;> decide

end CanonLaw.BookVI.Canon1396
