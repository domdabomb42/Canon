import Std

namespace CanonLaw.BookVII.Canon1462

/- Canon 1462: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §1: late exception not rejected but expenses possible. -/
def latePeremptoryExpenseLiability (litisFinitaException : Bool) (lateProposal : Bool) (notProvedNoMaliciousDelay : Bool) : Bool :=
  (litisFinitaException && lateProposal && notProvedNoMaliciousDelay)

/-- Sufficient local test: fixing notProvedNoMaliciousDelay = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem latePeremptoryExpenseLiability_blocked (litisFinitaException : Bool) (lateProposal : Bool) :
    latePeremptoryExpenseLiability litisFinitaException lateProposal false = false := by
  cases litisFinitaException <;> cases lateProposal <;> decide

/-- p2: Present during joinder and treat as incidental question. -/
def otherPeremptoryExceptionsJoinderDuty (peremptoryException : Bool) (notLitisFinitae : Bool) : Bool :=
  (peremptoryException && notLitisFinitae)

/-- Sufficient local test: fixing notLitisFinitae = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherPeremptoryExceptionsJoinderDuty_blocked (peremptoryException : Bool) :
    otherPeremptoryExceptionsJoinderDuty peremptoryException false = false := by
  cases peremptoryException <;> decide

/-- Cannot reject merely because late; expenses separately mandatory. -/
def latePeremptoryExceptionStillAdmissible (litisFinitaException : Bool) (lateProposal : Bool) : Bool :=
  (litisFinitaException && lateProposal)

/-- Sufficient local test: fixing lateProposal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem latePeremptoryExceptionStillAdmissible_blocked (litisFinitaException : Bool) :
    latePeremptoryExceptionStillAdmissible litisFinitaException false = false := by
  cases litisFinitaException <;> decide

/-- Expenses owed unless absence of malicious delay proved. -/
def latePeremptoryExpensesDuty (litisFinitaException : Bool) (lateProposal : Bool) (provedNoMaliciousDelay : Bool) : Bool :=
  (litisFinitaException && lateProposal && (!provedNoMaliciousDelay))

/-- Sufficient local test: fixing provedNoMaliciousDelay = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem latePeremptoryExpensesDuty_blocked (litisFinitaException : Bool) (lateProposal : Bool) :
    latePeremptoryExpensesDuty litisFinitaException lateProposal true = false := by
  cases litisFinitaException <;> cases lateProposal <;> decide

end CanonLaw.BookVII.Canon1462
