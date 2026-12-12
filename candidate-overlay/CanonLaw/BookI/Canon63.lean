import Std

namespace CanonLaw.BookI.Canon63

/- Canon 63: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: material concealment; exception for motu proprio rescript of favor. -/
def subreptionInvalid (omittedValidityRequired : Bool) (favorMotuProprio : Bool) : Bool :=
  (omittedValidityRequired && (!favorMotuProprio))

/-- Sufficient local test: fixing favorMotuProprio = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem subreptionInvalid_blocked (omittedValidityRequired : Bool) :
    subreptionInvalid omittedValidityRequired true = false := by
  cases omittedValidityRequired <;> decide

/-- §2: falsehood and no true proposed motivating reason. -/
def obreptionInvalid (falseStatement : Bool) (anyTrueMotivatingReason : Bool) : Bool :=
  (falseStatement && (!anyTrueMotivatingReason))

/-- Sufficient local test: fixing anyTrueMotivatingReason = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem obreptionInvalid_blocked (falseStatement : Bool) :
    obreptionInvalid falseStatement true = false := by
  cases falseStatement <;> decide

/-- §3: required truth at grant versus execution, not complete validity. -/
def truthAtRelevantTime (executorGiven : Bool) (trueAtGrant : Bool) (trueAtExecution : Bool) : Bool :=
  ((executorGiven && trueAtExecution) || ((!executorGiven) && trueAtGrant))

/-- Sufficient local test: fixing trueAtGrant = false, trueAtExecution = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem truthAtRelevantTime_blocked (executorGiven : Bool) :
    truthAtRelevantTime executorGiven false false = false := by
  cases executorGiven <;> decide

/-- Sufficient local test: fixing trueAtGrant = true, trueAtExecution = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem truthAtRelevantTime_sufficient (executorGiven : Bool) :
    truthAtRelevantTime executorGiven true true = true := by
  cases executorGiven <;> decide

/-- §1: only the material concealment ground is excepted, not the falsehood ground. -/
def concealmentException (favor : Bool) (motuProprio : Bool) : Bool :=
  (favor && motuProprio)

/-- Sufficient local test: fixing motuProprio = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem concealmentException_blocked (favor : Bool) :
    concealmentException favor false = false := by
  cases favor <;> decide

end CanonLaw.BookI.Canon63
