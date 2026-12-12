import Std

namespace CanonLaw.BookVII.Canon1411

/- Canon 1411: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: contract forum subject to agreement. -/
def contractForumTitle (contractEnteredOrPerformedInTerritory : Bool) (noDifferentTribunalAgreement : Bool) : Bool :=
  (contractEnteredOrPerformedInTerritory && noDifferentTribunalAgreement)

/-- Sufficient local test: fixing noDifferentTribunalAgreement = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contractForumTitle_blocked (contractEnteredOrPerformedInTerritory : Bool) :
    contractForumTitle contractEnteredOrPerformedInTerritory false = false := by
  cases contractEnteredOrPerformedInTerritory <;> decide

/-- §2: obligation arising from other title. -/
def nonContractualObligationForum (otherObligation : Bool) (originatedInTerritory : Bool) (performableInTerritory : Bool) : Bool :=
  (otherObligation && (originatedInTerritory || performableInTerritory))

/-- Sufficient local test: fixing otherObligation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonContractualObligationForum_blocked (originatedInTerritory : Bool) (performableInTerritory : Bool) :
    nonContractualObligationForum false originatedInTerritory performableInTerritory = false := by
  cases originatedInTerritory <;> cases performableInTerritory <;> decide

/-- Sufficient local test: fixing otherObligation = true, performableInTerritory = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonContractualObligationForum_sufficient (originatedInTerritory : Bool) :
    nonContractualObligationForum true originatedInTerritory true = true := by
  cases originatedInTerritory <;> decide

end CanonLaw.BookVII.Canon1411
