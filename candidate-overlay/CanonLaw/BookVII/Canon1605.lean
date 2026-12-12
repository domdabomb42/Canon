import Std

namespace CanonLaw.BookVII.Canon1605

/- Canon 1605: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Notary present. -/
def oralDebateNotaryDuty (oralDebateUnder1602Or1604 : Bool) : Bool :=
  oralDebateUnder1602Or1604

/-- Record discussion and conclusions under statutory trigger. -/
def oralDebateNotaryRecordDuty (oralDebate : Bool) (judgeOrders : Bool) (partyRequests : Bool) (judgeConsents : Bool) : Bool :=
  (oralDebate && (judgeOrders || (partyRequests && judgeConsents)))

/-- Sufficient local test: fixing oralDebate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralDebateNotaryRecordDuty_blocked (judgeOrders : Bool) (partyRequests : Bool) (judgeConsents : Bool) :
    oralDebateNotaryRecordDuty false judgeOrders partyRequests judgeConsents = false := by
  cases judgeOrders <;> cases partyRequests <;> cases judgeConsents <;> decide

/-- Sufficient local test: fixing oralDebate = true, judgeOrders = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralDebateNotaryRecordDuty_sufficient (partyRequests : Bool) (judgeConsents : Bool) :
    oralDebateNotaryRecordDuty true true partyRequests judgeConsents = true := by
  cases partyRequests <;> cases judgeConsents <;> decide

end CanonLaw.BookVII.Canon1605
