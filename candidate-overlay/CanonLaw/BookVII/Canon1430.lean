import Std

namespace CanonLaw.BookVII.Canon1430

/- Canon 1430: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Promoter of justice required. -/
def promoterAppointmentDuty (penalCase : Bool) (contentiousPublicGoodRisk : Bool) : Bool :=
  (penalCase || contentiousPublicGoodRisk)

/-- Sufficient local test: fixing contentiousPublicGoodRisk = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promoterAppointmentDuty_sufficient (penalCase : Bool) :
    promoterAppointmentDuty penalCase true = true := by
  cases penalCase <;> decide

/-- Official obligation to protect public good. -/
def promoterPublicGoodDuty (promoterOfJustice : Bool) : Bool :=
  promoterOfJustice

end CanonLaw.BookVII.Canon1430
