import Std

namespace CanonLaw.BookIV.Canon1102

/- Canon 1102: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: future condition invalidates. -/
def futureConditionInvalidity (marriageSubjectToFutureCondition : Bool) : Bool :=
  marriageSubjectToFutureCondition

/-- §2: invalidity from absent condition fact. -/
def pastPresentConditionInvalidity (pastOrPresentCondition : Bool) (conditionFactExists : Bool) : Bool :=
  (pastOrPresentCondition && (!conditionFactExists))

/-- Sufficient local test: fixing conditionFactExists = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastPresentConditionInvalidity_blocked (pastOrPresentCondition : Bool) :
    pastPresentConditionInvalidity pastOrPresentCondition true = false := by
  cases pastOrPresentCondition <;> decide

/-- §3: written permission concerns liceity, not condition truth. -/
def pastPresentConditionLiceityBar (pastOrPresentCondition : Bool) (localOrdinaryWrittenPermission : Bool) : Bool :=
  (pastOrPresentCondition && (!localOrdinaryWrittenPermission))

/-- Sufficient local test: fixing localOrdinaryWrittenPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastPresentConditionLiceityBar_blocked (pastOrPresentCondition : Bool) :
    pastPresentConditionLiceityBar pastOrPresentCondition true = false := by
  cases pastOrPresentCondition <;> decide

end CanonLaw.BookIV.Canon1102
