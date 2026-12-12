import Std

namespace CanonLaw.BookII.Canon328

/- Canon 328: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty of association cooperation where expedient and assistance to Christian works. -/
def cooperationDuty (layAssociationLeader : Bool) (cooperationExpedient : Bool) : Bool :=
  (layAssociationLeader && cooperationExpedient)

/-- Sufficient local test: fixing cooperationExpedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cooperationDuty_blocked (layAssociationLeader : Bool) :
    cooperationDuty layAssociationLeader false = false := by
  cases layAssociationLeader <;> decide

/-- Duty to foster assistance to Christian works, especially local works; includes apostolic-privilege associations. -/
def christianWorksAssistanceDuty (layAssociationLeader : Bool) : Bool :=
  layAssociationLeader

end CanonLaw.BookII.Canon328
