import Std

namespace CanonLaw.BookVII.Canon1727

/- Canon 1727: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: promoter's appeal grounds as assessed. -/
def promoterAppealGround (repairOfScandalInsufficient : Bool) (restorationOfJusticeInsufficient : Bool) : Bool :=
  (repairOfScandalInsufficient || restorationOfJusticeInsufficient)

/-- Sufficient local test: fixing restorationOfJusticeInsufficient = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promoterAppealGround_sufficient (repairOfScandalInsufficient : Bool) :
    promoterAppealGround repairOfScandalInsufficient true = true := by
  cases repairOfScandalInsufficient <;> decide

/-- p1: Appeal right even on such dismissal. -/
def accusedAppealDespiteDismissal (accused : Bool) (dismissedOnlyForFacultativePenaltyOr1344or1345 : Bool) : Bool :=
  (accused && dismissedOnlyForFacultativePenaltyOr1344or1345)

/-- Sufficient local test: fixing dismissedOnlyForFacultativePenaltyOr1344or1345 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem accusedAppealDespiteDismissal_blocked (accused : Bool) :
    accusedAppealDespiteDismissal accused false = false := by
  cases accused <;> decide

end CanonLaw.BookVII.Canon1727
