import Std

namespace CanonLaw.BookV.Canon1274

/- Canon 1274: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: special institute unless support otherwise arranged. -/
def diocesanClergySupportInstituteDuty (diocese : Bool) (noAlternativeProvision : Bool) : Bool :=
  (diocese && noAlternativeProvision)

/-- Sufficient local test: fixing noAlternativeProvision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanClergySupportInstituteDuty_blocked (diocese : Bool) :
    diocesanClergySupportInstituteDuty diocese false = false := by
  cases diocese <;> decide

/-- §2: institution for clerical social provision. -/
def conferenceSocialSecurityDuty (conference : Bool) (inadequateClericalSocialProvision : Bool) : Bool :=
  (conference && inadequateClericalSocialProvision)

/-- Sufficient local test: fixing inadequateClericalSocialProvision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceSocialSecurityDuty_blocked (conference : Bool) :
    conferenceSocialSecurityDuty conference false = false := by
  cases conference <;> decide

/-- §3: fund for obligations, needs, and interdiocesan assistance. -/
def diocesanCommonFundDuty (diocese : Bool) (commonFundNecessary : Bool) : Bool :=
  (diocese && commonFundNecessary)

/-- Sufficient local test: fixing commonFundNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanCommonFundDuty_blocked (diocese : Bool) :
    diocesanCommonFundDuty diocese false = false := by
  cases diocese <;> decide

/-- §4: alternative arrangement for §§2–3 aims. -/
def cooperativeProvisionRoute (localCircumstancesSupport : Bool) (cooperativeArrangement : Bool) : Bool :=
  (localCircumstancesSupport && cooperativeArrangement)

/-- Sufficient local test: fixing cooperativeArrangement = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cooperativeProvisionRoute_blocked (localCircumstancesSupport : Bool) :
    cooperativeProvisionRoute localCircumstancesSupport false = false := by
  cases localCircumstancesSupport <;> decide

/-- §5: seek civil recognition when possible. -/
def civilRecognitionDuty (institute : Bool) (civilRecognitionPossible : Bool) : Bool :=
  (institute && civilRecognitionPossible)

/-- Sufficient local test: fixing civilRecognitionPossible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilRecognitionDuty_blocked (institute : Bool) :
    civilRecognitionDuty institute false = false := by
  cases institute <;> decide

end CanonLaw.BookV.Canon1274
