import Std

namespace CanonLaw.BookI.Canon14

/- Canon 14: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Legal doubt, including invalidating/disqualifying laws; does not resolve underlying fact. -/
def noObligationFromLegalDoubt (legalDoubt : Bool) : Bool :=
  legalDoubt

/-- Factual doubt: competence rule, not automatic dispensation. -/
def ordinaryMayDispense (factDoubt : Bool) (ordinary : Bool) (reserved : Bool) (usuallyGranted : Bool) : Bool :=
  (factDoubt && ordinary && ((!reserved) || usuallyGranted))

/-- Sufficient local test: fixing ordinary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryMayDispense_blocked (factDoubt : Bool) (reserved : Bool) (usuallyGranted : Bool) :
    ordinaryMayDispense factDoubt false reserved usuallyGranted = false := by
  cases factDoubt <;> cases reserved <;> cases usuallyGranted <;> decide

/-- Sufficient local test: fixing factDoubt = true, ordinary = true, usuallyGranted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryMayDispense_sufficient (reserved : Bool) :
    ordinaryMayDispense true true reserved true = true := by
  cases reserved <;> decide

end CanonLaw.BookI.Canon14
