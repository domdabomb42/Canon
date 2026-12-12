import Std

namespace CanonLaw.BookVII.Canon1524

/- Canon 1524: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: validity requirements. -/
def renunciationValidityGate (written : Bool) (signedByPartyOrSpecialMandateProcurator : Bool) (communicated : Bool) (otherPartyAcceptedOrNotChallenged : Bool) (judgeAccepted : Bool) : Bool :=
  (written && signedByPartyOrSpecialMandateProcurator && communicated && otherPartyAcceptedOrNotChallenged && judgeAccepted)

/-- Sufficient local test: fixing judgeAccepted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem renunciationValidityGate_blocked (written : Bool) (signedByPartyOrSpecialMandateProcurator : Bool) (communicated : Bool) (otherPartyAcceptedOrNotChallenged : Bool) :
    renunciationValidityGate written signedByPartyOrSpecialMandateProcurator communicated otherPartyAcceptedOrNotChallenged false = false := by
  cases written <;> cases signedByPartyOrSpecialMandateProcurator <;> cases communicated <;> cases otherPartyAcceptedOrNotChallenged <;> decide

/-- p1: Distinguish trial renunciation and act renunciation. -/
def renunciationStanding (petitioner : Bool) (renouncesTrial : Bool) (partyRenouncesProcessActs : Bool) : Bool :=
  ((petitioner && renouncesTrial) || partyRenouncesProcessActs)

/-- Sufficient local test: fixing renouncesTrial = false, partyRenouncesProcessActs = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem renunciationStanding_blocked (petitioner : Bool) :
    renunciationStanding petitioner false false = false := by
  cases petitioner <;> decide

/-- Sufficient local test: fixing partyRenouncesProcessActs = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem renunciationStanding_sufficient (petitioner : Bool) (renouncesTrial : Bool) :
    renunciationStanding petitioner renouncesTrial true = true := by
  cases petitioner <;> cases renouncesTrial <;> decide

/-- p2: Representative's additional requirement. -/
def representativeRenunciationConsentGate (guardianOrJuridicAdministrator : Bool) (requiredCounselOrConsent : Bool) : Bool :=
  (guardianOrJuridicAdministrator && requiredCounselOrConsent)

/-- Sufficient local test: fixing requiredCounselOrConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem representativeRenunciationConsentGate_blocked (guardianOrJuridicAdministrator : Bool) :
    representativeRenunciationConsentGate guardianOrJuridicAdministrator false = false := by
  cases guardianOrJuridicAdministrator <;> decide

end CanonLaw.BookVII.Canon1524
