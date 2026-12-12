import Std

namespace CanonLaw.BookV.Canon1277

/- Canon 1277: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Required consent for diocesan extraordinary administration. -/
def extraordinaryAdministrationConsentGate (financeCouncilConsent : Bool) (consultorsConsent : Bool) : Bool :=
  (financeCouncilConsent && consultorsConsent)

/-- Sufficient local test: fixing consultorsConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraordinaryAdministrationConsentGate_blocked (financeCouncilConsent : Bool) :
    extraordinaryAdministrationConsentGate financeCouncilConsent false = false := by
  cases financeCouncilConsent <;> decide

/-- Consultation obligation distinct from extraordinary-act consent. -/
def importantAdministrationConsultationDuty (diocesanBishop : Bool) (moreImportantAdministration : Bool) : Bool :=
  (diocesanBishop && moreImportantAdministration)

/-- Sufficient local test: fixing moreImportantAdministration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem importantAdministrationConsultationDuty_blocked (diocesanBishop : Bool) :
    importantAdministrationConsultationDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- Both consents normally required; special cases excluded from ordinary rule. -/
def extraordinaryConsentRequired (extraordinaryAdministration : Bool) (specialUniversalLawOrFoundationCase : Bool) : Bool :=
  (extraordinaryAdministration && (!specialUniversalLawOrFoundationCase))

/-- Sufficient local test: fixing specialUniversalLawOrFoundationCase = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraordinaryConsentRequired_blocked (extraordinaryAdministration : Bool) :
    extraordinaryConsentRequired extraordinaryAdministration true = false := by
  cases extraordinaryAdministration <;> decide

/-- Conference defines acts of extraordinary administration. -/
def conferenceExtraordinaryClassificationCompetence (bishopsConference : Bool) : Bool :=
  bishopsConference

end CanonLaw.BookV.Canon1277
