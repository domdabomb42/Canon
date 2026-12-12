import Std

namespace CanonLaw.BookIV.Canon845

/- Canon 845: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: sacraments imprinting character not repeated. -/
def nonRepetitionRule (baptismConfirmationOrOrders : Bool) (validlyConferred : Bool) : Bool :=
  (baptismConfirmationOrOrders && validlyConferred)

/-- Sufficient local test: fixing validlyConferred = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonRepetitionRule_blocked (baptismConfirmationOrOrders : Bool) :
    nonRepetitionRule baptismConfirmationOrOrders false = false := by
  cases baptismConfirmationOrOrders <;> decide

/-- §2: conditional conferral only following inquiry and prudent doubt. -/
def conditionalConferralDuty (characterSacrament : Bool) (diligentInquiry : Bool) (prudentDoubtOfFactOrValidity : Bool) : Bool :=
  (characterSacrament && diligentInquiry && prudentDoubtOfFactOrValidity)

/-- Sufficient local test: fixing prudentDoubtOfFactOrValidity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conditionalConferralDuty_blocked (characterSacrament : Bool) (diligentInquiry : Bool) :
    conditionalConferralDuty characterSacrament diligentInquiry false = false := by
  cases characterSacrament <;> cases diligentInquiry <;> decide

end CanonLaw.BookIV.Canon845
