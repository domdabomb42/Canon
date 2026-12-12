import Std

namespace CanonLaw.BookII.Canon237

/- Canon 237: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: diocesan major seminary where both possible and expedient; alternative provision otherwise; amended §2 separate. -/
def majorSeminaryDuty (possible : Bool) (expedient : Bool) : Bool :=
  (possible && expedient)

/-- Sufficient local test: fixing expedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem majorSeminaryDuty_blocked (possible : Bool) :
    majorSeminaryDuty possible false = false := by
  cases possible <;> decide

/-- [p1] Other seminary or interdiocesan alternative. -/
def alternativeSeminaryProvisionDuty (diocese : Bool) (majorSeminaryPossibleAndExpedient : Bool) : Bool :=
  (diocese && (!majorSeminaryPossibleAndExpedient))

/-- Sufficient local test: fixing majorSeminaryPossibleAndExpedient = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alternativeSeminaryProvisionDuty_blocked (diocese : Bool) :
    alternativeSeminaryProvisionDuty diocese true = false := by
  cases diocese <;> decide

/-- [p2] 2022 confirmation wording; both confirmations required. -/
def interdiocesanErectionGate (competentConferenceOrBishops : Bool) (confirmationErection : Bool) (confirmationStatutes : Bool) : Bool :=
  (competentConferenceOrBishops && confirmationErection && confirmationStatutes)

/-- Sufficient local test: fixing confirmationStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interdiocesanErectionGate_blocked (competentConferenceOrBishops : Bool) (confirmationErection : Bool) :
    interdiocesanErectionGate competentConferenceOrBishops confirmationErection false = false := by
  cases competentConferenceOrBishops <;> cases confirmationErection <;> decide

end CanonLaw.BookII.Canon237
