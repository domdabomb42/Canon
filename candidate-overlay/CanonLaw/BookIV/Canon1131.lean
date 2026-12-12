import Std

namespace CanonLaw.BookIV.Canon1131

/- Canon 1131: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Investigations and specified participants observe secrecy. -/
def secrecyDuty (secretMarriagePermission : Bool) : Bool :=
  secretMarriagePermission

/-- Premarriage investigation is secret. -/
def secretInvestigationDuty (secretMarriageAuthorized : Bool) : Bool :=
  secretMarriageAuthorized

/-- Designated participants preserve secrecy, subject to 1132 ordinary exception. -/
def secretMarriageParticipantDuty (secretMarriageAuthorized : Bool) (ordinaryOrAssistantOrWitnessOrSpouse : Bool) : Bool :=
  (secretMarriageAuthorized && ordinaryOrAssistantOrWitnessOrSpouse)

/-- Sufficient local test: fixing ordinaryOrAssistantOrWitnessOrSpouse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secretMarriageParticipantDuty_blocked (secretMarriageAuthorized : Bool) :
    secretMarriageParticipantDuty secretMarriageAuthorized false = false := by
  cases secretMarriageAuthorized <;> decide

end CanonLaw.BookIV.Canon1131
