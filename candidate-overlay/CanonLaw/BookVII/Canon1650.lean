import Std

namespace CanonLaw.BookVII.Canon1650

/- Canon 1650: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: discretionary provisional execution. -/
def provisionalExecutionGate (necessarySupportOrOtherJustCause : Bool) (guaranteesIfRequired : Bool) : Bool :=
  (necessarySupportOrOtherJustCause && guaranteesIfRequired)

/-- Sufficient local test: fixing guaranteesIfRequired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provisionalExecutionGate_blocked (necessarySupportOrOtherJustCause : Bool) :
    provisionalExecutionGate necessarySupportOrOtherJustCause false = false := by
  cases necessarySupportOrOtherJustCause <;> decide

/-- p3: May suspend or require guarantee; not automatic suspension. -/
def challengedProvisionalExecutionSuspensionGate (provisionalExecution : Bool) (challengeProbablyFounded : Bool) (irreparableDamagePossible : Bool) : Bool :=
  (provisionalExecution && challengeProbablyFounded && irreparableDamagePossible)

/-- Sufficient local test: fixing irreparableDamagePossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem challengedProvisionalExecutionSuspensionGate_blocked (provisionalExecution : Bool) (challengeProbablyFounded : Bool) :
    challengedProvisionalExecutionSuspensionGate provisionalExecution challengeProbablyFounded false = false := by
  cases provisionalExecution <;> cases challengeProbablyFounded <;> decide

/-- p1: Ordinary final execution route; decree required by 1651. -/
def finalSentenceExecutionRoute (resJudicata : Bool) (restitutionSuspension : Bool) : Bool :=
  (resJudicata && (!restitutionSuspension))

/-- Sufficient local test: fixing restitutionSuspension = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem finalSentenceExecutionRoute_blocked (resJudicata : Bool) :
    finalSentenceExecutionRoute resJudicata true = false := by
  cases resJudicata <;> decide

/-- Ex officio or party request; not automatic enforcement. -/
def provisionalExecutionAuthorityGate (sentencingJudge : Bool) (appellateJudge : Bool) (appealProposed : Bool) (justCauseOrSupport : Bool) (guaranteesIfWarranted : Bool) : Bool :=
  ((sentencingJudge || (appellateJudge && appealProposed)) && justCauseOrSupport && guaranteesIfWarranted)

/-- Sufficient local test: fixing guaranteesIfWarranted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provisionalExecutionAuthorityGate_blocked (sentencingJudge : Bool) (appellateJudge : Bool) (appealProposed : Bool) (justCauseOrSupport : Bool) :
    provisionalExecutionAuthorityGate sentencingJudge appellateJudge appealProposed justCauseOrSupport false = false := by
  cases sentencingJudge <;> cases appellateJudge <;> cases appealProposed <;> cases justCauseOrSupport <;> decide

/-- Sufficient local test: fixing sentencingJudge = true, justCauseOrSupport = true, guaranteesIfWarranted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provisionalExecutionAuthorityGate_sufficient (appellateJudge : Bool) (appealProposed : Bool) :
    provisionalExecutionAuthorityGate true appellateJudge appealProposed true true = true := by
  cases appellateJudge <;> cases appealProposed <;> decide

end CanonLaw.BookVII.Canon1650
