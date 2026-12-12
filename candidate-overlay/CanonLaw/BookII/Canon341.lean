import Std

namespace CanonLaw.BookII.Canon341

/- Canon 341: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: necessary gates to obligatory conciliar decree. -/
def decreeBindingGate (papalApprovalWithFathers : Bool) (papalConfirmation : Bool) (promulgatedByOrder : Bool) : Bool :=
  (papalApprovalWithFathers && papalConfirmation && promulgatedByOrder)

/-- Sufficient local test: fixing promulgatedByOrder = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem decreeBindingGate_blocked (papalApprovalWithFathers : Bool) (papalConfirmation : Bool) :
    decreeBindingGate papalApprovalWithFathers papalConfirmation false = false := by
  cases papalApprovalWithFathers <;> cases papalConfirmation <;> decide

/-- [p2] Force of dispersed collegial decrees subject to promulgation and confirmation. -/
def dispersedDecreeForceGate (collegialAct : Bool) (papalConfirmation : Bool) (promulgatedByOrder : Bool) : Bool :=
  (collegialAct && papalConfirmation && promulgatedByOrder)

/-- Sufficient local test: fixing promulgatedByOrder = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dispersedDecreeForceGate_blocked (collegialAct : Bool) (papalConfirmation : Bool) :
    dispersedDecreeForceGate collegialAct papalConfirmation false = false := by
  cases collegialAct <;> cases papalConfirmation <;> decide

end CanonLaw.BookII.Canon341
