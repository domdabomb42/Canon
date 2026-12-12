import Std

namespace CanonLaw.BookII.Canon319

/- Canon 319: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: annual account of administration to competent authority; §2 offerings account. -/
def annualAccountDuty (legitimatelyErectedPublicAssociation : Bool) (otherProvision : Bool) : Bool :=
  (legitimatelyErectedPublicAssociation && (!otherProvision))

/-- Sufficient local test: fixing otherProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem annualAccountDuty_blocked (legitimatelyErectedPublicAssociation : Bool) :
    annualAccountDuty legitimatelyErectedPublicAssociation true = false := by
  cases legitimatelyErectedPublicAssociation <;> decide

/-- [p1] Default governance of property. -/
def publicGoodsAdministrationGate (publicAssociation : Bool) (noAlternativeProvision : Bool) (statutesObserved : Bool) (higherDirectionObserved : Bool) : Bool :=
  (publicAssociation && noAlternativeProvision && statutesObserved && higherDirectionObserved)

/-- Sufficient local test: fixing higherDirectionObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicGoodsAdministrationGate_blocked (publicAssociation : Bool) (noAlternativeProvision : Bool) (statutesObserved : Bool) :
    publicGoodsAdministrationGate publicAssociation noAlternativeProvision statutesObserved false = false := by
  cases publicAssociation <;> cases noAlternativeProvision <;> cases statutesObserved <;> decide

/-- [p2] Accounting of expenditure distinct from annual administration report. -/
def offeringsAccountDuty (publicAssociation : Bool) (collectedOfferingsOrAlms : Bool) : Bool :=
  (publicAssociation && collectedOfferingsOrAlms)

/-- Sufficient local test: fixing collectedOfferingsOrAlms = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem offeringsAccountDuty_blocked (publicAssociation : Bool) :
    offeringsAccountDuty publicAssociation false = false := by
  cases publicAssociation <;> decide

end CanonLaw.BookII.Canon319
