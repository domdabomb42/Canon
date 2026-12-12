import Std

namespace CanonLaw.BookII.Canon396

/- Canon 396: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: whole-diocese cycle; annual partial visits separately required. -/
def visitationCycleOverdue (diocesanBishop : Bool) (yearsSinceCompleteVisit : Nat) : Bool :=
  (diocesanBishop && (decide (yearsSinceCompleteVisit > 5)))

/-- [p2] Free choice of clerical assistants; contrary privilege/custom rejected. -/
def visitationAssistantChoice (bishop : Bool) (visitation : Bool) : Bool :=
  (bishop && visitation)

/-- Sufficient local test: fixing visitation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem visitationAssistantChoice_blocked (bishop : Bool) :
    visitationAssistantChoice bishop false = false := by
  cases bishop <;> decide

end CanonLaw.BookII.Canon396
