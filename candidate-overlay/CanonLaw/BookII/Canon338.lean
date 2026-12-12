import Std

namespace CanonLaw.BookII.Canon338

/- Canon 338: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exclusive competence to summon ecumenical council. -/
def convokeCouncilCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- [p2] Approval of added questions; pope sets order. -/
def councilQuestionAdditionGate (councilFather : Bool) (papalApproval : Bool) : Bool :=
  (councilFather && papalApproval)

/-- Sufficient local test: fixing papalApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem councilQuestionAdditionGate_blocked (councilFather : Bool) :
    councilQuestionAdditionGate councilFather false = false := by
  cases councilFather <;> decide

end CanonLaw.BookII.Canon338
