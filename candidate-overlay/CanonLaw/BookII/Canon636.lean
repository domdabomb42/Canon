import Std

namespace CanonLaw.BookII.Canon636

/- Canon 636: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: officer distinct from major superior. -/
def separateFinanceOfficerDuty (instituteOrMajorSuperiorProvince : Bool) : Bool :=
  instituteOrMajorSuperiorProvince

/-- [p2] Account to competent authority in required manner/time. -/
def instituteFinanceAccountDuty (financeOfficerOrAdministrator : Bool) (accountDueUnderProperLaw : Bool) : Bool :=
  (financeOfficerOrAdministrator && accountDueUnderProperLaw)

/-- Sufficient local test: fixing accountDueUnderProperLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteFinanceAccountDuty_blocked (financeOfficerOrAdministrator : Bool) :
    instituteFinanceAccountDuty financeOfficerOrAdministrator false = false := by
  cases financeOfficerOrAdministrator <;> decide

end CanonLaw.BookII.Canon636
