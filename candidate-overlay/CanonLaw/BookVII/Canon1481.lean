import Std

namespace CanonLaw.BookVII.Canon1481

/- Canon 1481: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: accused always must have advocate. -/
def penalDefenseDuty (penalTrial : Bool) (accused : Bool) : Bool :=
  (penalTrial && accused)

/-- Sufficient local test: fixing accused = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penalDefenseDuty_blocked (penalTrial : Bool) :
    penalDefenseDuty penalTrial false = false := by
  cases penalTrial <;> decide

/-- p1: Personal participation option. -/
def personalLitigationGate (mandatoryRepresentationException : Bool) (judgeRequiresAssistance : Bool) : Bool :=
  ((!mandatoryRepresentationException) && (!judgeRequiresAssistance))

/-- Sufficient local test: fixing judgeRequiresAssistance = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem personalLitigationGate_blocked (mandatoryRepresentationException : Bool) :
    personalLitigationGate mandatoryRepresentationException true = false := by
  cases mandatoryRepresentationException <;> decide

/-- p3: Appointment ex officio. -/
def courtAppointedDefenderDuty (contentiousMinorOrPublicGood : Bool) (marriageCase : Bool) (partyLacksDefender : Bool) : Bool :=
  (contentiousMinorOrPublicGood && (!marriageCase) && partyLacksDefender)

/-- Sufficient local test: fixing partyLacksDefender = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem courtAppointedDefenderDuty_blocked (contentiousMinorOrPublicGood : Bool) (marriageCase : Bool) :
    courtAppointedDefenderDuty contentiousMinorOrPublicGood marriageCase false = false := by
  cases contentiousMinorOrPublicGood <;> cases marriageCase <;> decide

end CanonLaw.BookVII.Canon1481
