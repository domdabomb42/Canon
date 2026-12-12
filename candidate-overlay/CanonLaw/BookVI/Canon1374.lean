import Std

namespace CanonLaw.BookVI.Canon1374

/- Canon 1374: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Specific interdict ground; membership other sanction. -/
def antiChurchAssociationInterdictGround (associationPlotsAgainstChurch : Bool) (promotesOrHoldsOffice : Bool) : Bool :=
  (associationPlotsAgainstChurch && promotesOrHoldsOffice)

/-- Sufficient local test: fixing promotesOrHoldsOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem antiChurchAssociationInterdictGround_blocked (associationPlotsAgainstChurch : Bool) :
    antiChurchAssociationInterdictGround associationPlotsAgainstChurch false = false := by
  cases associationPlotsAgainstChurch <;> decide

/-- Membership is separate just-penalty ground from promotion/office interdict. -/
def antiChurchAssociationMembershipGround (associationPlotsAgainstChurch : Bool) (joinsAssociation : Bool) : Bool :=
  (associationPlotsAgainstChurch && joinsAssociation)

/-- Sufficient local test: fixing joinsAssociation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem antiChurchAssociationMembershipGround_blocked (associationPlotsAgainstChurch : Bool) :
    antiChurchAssociationMembershipGround associationPlotsAgainstChurch false = false := by
  cases associationPlotsAgainstChurch <;> decide

end CanonLaw.BookVI.Canon1374
