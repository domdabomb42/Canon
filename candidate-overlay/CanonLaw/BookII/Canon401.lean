import Std

namespace CanonLaw.BookII.Canon401

/- Canon 401: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: request not automatic vacancy. -/
def resignationRequested (diocesanBishop : Bool) (age : Nat) : Bool :=
  (diocesanBishop && (decide (age ≥ 75)))

/-- [p2] Urgent request to resign, not automatic cessation. -/
def graveCauseResignationRequest (diocesanBishop : Bool) (illnessOrOtherGraveCause : Bool) (lessAbleToFulfillOffice : Bool) : Bool :=
  (diocesanBishop && illnessOrOtherGraveCause && lessAbleToFulfillOffice)

/-- Sufficient local test: fixing lessAbleToFulfillOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem graveCauseResignationRequest_blocked (diocesanBishop : Bool) (illnessOrOtherGraveCause : Bool) :
    graveCauseResignationRequest diocesanBishop illnessOrOtherGraveCause false = false := by
  cases diocesanBishop <;> cases illnessOrOtherGraveCause <;> decide

end CanonLaw.BookII.Canon401
