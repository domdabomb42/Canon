import Std

namespace CanonLaw.BookV.Canon1301

/- Canon 1301: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: treated as nonexistent. -/
def contraryTestamentClauseEffect (stipulationContraryOrdinaryExecutorRight : Bool) : Bool :=
  stipulationContraryOrdinaryExecutorRight

/-- §1: ordinary executor of both inter vivos and testamentary dispositions. -/
def ordinaryExecutorCompetence (ordinary : Bool) (piousDisposition : Bool) : Bool :=
  (ordinary && piousDisposition)

/-- Sufficient local test: fixing piousDisposition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryExecutorCompetence_blocked (ordinary : Bool) :
    ordinaryExecutorCompetence ordinary false = false := by
  cases ordinary <;> decide

/-- §2: oversight including visitation. -/
def ordinaryExecutionOversightDuty (ordinary : Bool) (piousDisposition : Bool) : Bool :=
  (ordinary && piousDisposition)

/-- Sufficient local test: fixing piousDisposition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryExecutionOversightDuty_blocked (ordinary : Bool) :
    ordinaryExecutionOversightDuty ordinary false = false := by
  cases ordinary <;> decide

/-- §2: accounting to Ordinary. -/
def otherExecutorAccountDuty (otherExecutor : Bool) (functionCompleted : Bool) : Bool :=
  (otherExecutor && functionCompleted)

/-- Sufficient local test: fixing functionCompleted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherExecutorAccountDuty_blocked (otherExecutor : Bool) :
    otherExecutorAccountDuty otherExecutor false = false := by
  cases otherExecutor <;> decide

end CanonLaw.BookV.Canon1301
