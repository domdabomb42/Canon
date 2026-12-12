import Std

namespace CanonLaw.BookI.Canon41

/- Canon 41: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exception to rule forbidding mere executor to refuse. -/
def refusalException (mereExecutor : Bool) (manifestNullity : Bool) (graveUnsustainable : Bool) (unfulfilledCondition : Bool) : Bool :=
  (mereExecutor && (manifestNullity || graveUnsustainable || unfulfilledCondition))

/-- Sufficient local test: fixing mereExecutor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem refusalException_blocked (manifestNullity : Bool) (graveUnsustainable : Bool) (unfulfilledCondition : Bool) :
    refusalException false manifestNullity graveUnsustainable unfulfilledCondition = false := by
  cases manifestNullity <;> cases graveUnsustainable <;> cases unfulfilledCondition <;> decide

/-- Sufficient local test: fixing mereExecutor = true, unfulfilledCondition = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem refusalException_sufficient (manifestNullity : Bool) (graveUnsustainable : Bool) :
    refusalException true manifestNullity graveUnsustainable true = true := by
  cases manifestNullity <;> cases graveUnsustainable <;> decide

/-- Suspension due to person/place circumstances; not invalidity. -/
def mustSuspend (mereExecutor : Bool) (inopportuneCircumstances : Bool) : Bool :=
  (mereExecutor && inopportuneCircumstances)

/-- Sufficient local test: fixing inopportuneCircumstances = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mustSuspend_blocked (mereExecutor : Bool) :
    mustSuspend mereExecutor false = false := by
  cases mereExecutor <;> decide

/-- Immediate notification duty for cases covered by this canon. -/
def mustNotifyIssuer (refusalOrSuspensionUnderCanon : Bool) : Bool :=
  refusalOrSuspensionUnderCanon

/-- Refusal is distinct from mandated suspension and notification. -/
def refusalForbidden (mereExecutor : Bool) (manifestNullity : Bool) (graveUnsustainable : Bool) (unfulfilledCondition : Bool) : Bool :=
  (mereExecutor && (!(manifestNullity || graveUnsustainable || unfulfilledCondition)))

/-- Sufficient local test: fixing unfulfilledCondition = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem refusalForbidden_blocked (mereExecutor : Bool) (manifestNullity : Bool) (graveUnsustainable : Bool) :
    refusalForbidden mereExecutor manifestNullity graveUnsustainable true = false := by
  cases mereExecutor <;> cases manifestNullity <;> cases graveUnsustainable <;> decide

end CanonLaw.BookI.Canon41
