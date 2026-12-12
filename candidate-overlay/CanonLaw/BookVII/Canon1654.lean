import Std

namespace CanonLaw.BookVII.Canon1654

/- Canon 1654: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: refrain, inform parties and refer to issuing tribunal. -/
def executorReferralDuty (nullityOrManifestInjusticeDiscovered : Bool) : Bool :=
  nullityOrManifestInjusticeDiscovered

/-- p1: Execute according to plain sense. -/
def executorLiteralMeaningDuty (executor : Bool) (sentenceLeavesDiscretion : Bool) : Bool :=
  (executor && (!sentenceLeavesDiscretion))

/-- Sufficient local test: fixing sentenceLeavesDiscretion = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executorLiteralMeaningDuty_blocked (executor : Bool) :
    executorLiteralMeaningDuty executor true = false := by
  cases executor <;> decide

/-- p2: Executor cannot hear merits objections; must refer discovered nullity or manifest injustice. -/
def executorMeritsExceptionBar (executor : Bool) (meritsException : Bool) : Bool :=
  (executor && meritsException)

/-- Sufficient local test: fixing meritsException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executorMeritsExceptionBar_blocked (executor : Bool) :
    executorMeritsExceptionBar executor false = false := by
  cases executor <;> decide

end CanonLaw.BookVII.Canon1654
