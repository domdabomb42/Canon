import Std

namespace CanonLaw.BookIII.Canon774

/- Canon 774: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: formation obligation. -/
def familyCatechesisDuty (parentOrSubstituteOrSponsor : Bool) : Bool :=
  parentOrSubstituteOrSponsor

/-- [p1] All members share catechetical solicitude according to role under legitimate authority. -/
def sharedCatechesisDuty (churchMember : Bool) (ownRole : Bool) (underLegitimateDirection : Bool) : Bool :=
  (churchMember && ownRole && underLegitimateDirection)

/-- Sufficient local test: fixing underLegitimateDirection = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sharedCatechesisDuty_blocked (churchMember : Bool) (ownRole : Bool) :
    sharedCatechesisDuty churchMember ownRole false = false := by
  cases churchMember <;> cases ownRole <;> decide

end CanonLaw.BookIII.Canon774
