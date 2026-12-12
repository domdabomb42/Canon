import Std

namespace CanonLaw.BookVII.Canon1530

/- Canon 1530: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Judge must question parties in these cases. -/
def partyQuestioningDuty (partyRequests : Bool) (publicInterestFactNeedsCertainty : Bool) : Bool :=
  (partyRequests || publicInterestFactNeedsCertainty)

/-- Sufficient local test: fixing publicInterestFactNeedsCertainty = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem partyQuestioningDuty_sufficient (partyRequests : Bool) :
    partyQuestioningDuty partyRequests true = true := by
  cases partyRequests <;> decide

/-- General discretionary power distinct from mandatory interrogation. -/
def partyQuestioningPermission (judge : Bool) (party : Bool) : Bool :=
  (judge && party)

/-- Sufficient local test: fixing party = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem partyQuestioningPermission_blocked (judge : Bool) :
    partyQuestioningPermission judge false = false := by
  cases judge <;> decide

end CanonLaw.BookVII.Canon1530
