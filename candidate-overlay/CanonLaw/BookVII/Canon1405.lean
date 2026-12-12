import Std

namespace CanonLaw.BookVII.Canon1405

/- Canon 1405: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: review requires prior mandate. -/
def specificPapalConfirmationReviewGate (specificallyConfirmed : Bool) (priorPapalMandate : Bool) : Bool :=
  ((!specificallyConfirmed) || priorPapalMandate)

/-- Sufficient local test: fixing priorPapalMandate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specificPapalConfirmationReviewGate_sufficient (specificallyConfirmed : Bool) :
    specificPapalConfirmationReviewGate specificallyConfirmed true = true := by
  cases specificallyConfirmed <;> decide

/-- §1 nn.1–4: reservation categories; common c.1401 scope supplied. -/
def papalReservedForum (highestStateOffice : Bool) (cardinal : Bool) (apostolicLegate : Bool) (bishop : Bool) (penalCase : Bool) (popeCalledCase : Bool) : Bool :=
  (highestStateOffice || cardinal || apostolicLegate || (bishop && penalCase) || popeCalledCase)

/-- Sufficient local test: fixing popeCalledCase = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem papalReservedForum_sufficient (highestStateOffice : Bool) (cardinal : Bool) (apostolicLegate : Bool) (bishop : Bool) (penalCase : Bool) :
    papalReservedForum highestStateOffice cardinal apostolicLegate bishop penalCase true = true := by
  cases highestStateOffice <;> cases cardinal <;> cases apostolicLegate <;> cases bishop <;> cases penalCase <;> decide

/-- §3 nn.1–3: specific Rota reservation; papal calling and overlapping reservations adjudicated separately. -/
def rotaReservedForum (bishop : Bool) (contentiousCase : Bool) (exception1419p2 : Bool) (abbotPrimateOrCongregationSuperior : Bool) (pontificalInstituteSupremeModerator : Bool) (ecclesialPersonWithoutLowerSuperior : Bool) : Bool :=
  ((bishop && contentiousCase && (!exception1419p2)) || abbotPrimateOrCongregationSuperior || pontificalInstituteSupremeModerator || ecclesialPersonWithoutLowerSuperior)

/-- Sufficient local test: fixing ecclesialPersonWithoutLowerSuperior = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rotaReservedForum_sufficient (bishop : Bool) (contentiousCase : Bool) (exception1419p2 : Bool) (abbotPrimateOrCongregationSuperior : Bool) (pontificalInstituteSupremeModerator : Bool) :
    rotaReservedForum bishop contentiousCase exception1419p2 abbotPrimateOrCongregationSuperior pontificalInstituteSupremeModerator true = true := by
  cases bishop <;> cases contentiousCase <;> cases exception1419p2 <;> cases abbotPrimateOrCongregationSuperior <;> cases pontificalInstituteSupremeModerator <;> decide

end CanonLaw.BookVII.Canon1405
