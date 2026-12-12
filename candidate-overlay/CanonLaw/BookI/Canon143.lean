import Std

namespace CanonLaw.BookI.Canon143

/- Canon 143: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: cessation upon loss of office. -/
def ordinaryPowerCeases (officeLost : Bool) : Bool :=
  officeLost

/-- §2: suspensive effect in specified cases. -/
def ordinaryPowerSuspended (legitimateAppealOrRecourse : Bool) (privationOrRemoval : Bool) (contraryLaw : Bool) : Bool :=
  (legitimateAppealOrRecourse && privationOrRemoval && (!contraryLaw))

/-- Sufficient local test: fixing contraryLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryPowerSuspended_blocked (legitimateAppealOrRecourse : Bool) (privationOrRemoval : Bool) :
    ordinaryPowerSuspended legitimateAppealOrRecourse privationOrRemoval true = false := by
  cases legitimateAppealOrRecourse <;> cases privationOrRemoval <;> decide

end CanonLaw.BookI.Canon143
