import Std

namespace CanonLaw.BookV.Canon1302

/- Canon 1302: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: do not accept if notification entirely forbidden. -/
def trustAcceptanceBar (donorExpresslyEntirelyForbidsNotice : Bool) : Bool :=
  donorExpresslyEntirelyForbidsNotice

/-- §1: disclose all assets and burdens to competent Ordinary. -/
def trustDisclosureDuty (acceptedPiousTrust : Bool) : Bool :=
  acceptedPiousTrust

/-- §2: safe placement and oversight of execution. -/
def ordinaryTrustSafeguardDuty (ordinary : Bool) (piousTrust : Bool) : Bool :=
  (ordinary && piousTrust)

/-- Sufficient local test: fixing piousTrust = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryTrustSafeguardDuty_blocked (ordinary : Bool) :
    ordinaryTrustSafeguardDuty ordinary false = false := by
  cases ordinary <;> decide

/-- §3: competent Ordinary local when qualifying designation. -/
def localOrdinaryTrustRoute (religiousOrSocietyMember : Bool) (entrustedTrust : Bool) (designatedLocalOrPiousPurpose : Bool) : Bool :=
  (religiousOrSocietyMember && entrustedTrust && designatedLocalOrPiousPurpose)

/-- Sufficient local test: fixing designatedLocalOrPiousPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localOrdinaryTrustRoute_blocked (religiousOrSocietyMember : Bool) (entrustedTrust : Bool) :
    localOrdinaryTrustRoute religiousOrSocietyMember entrustedTrust false = false := by
  cases religiousOrSocietyMember <;> cases entrustedTrust <;> decide

/-- §3: otherwise major superior in specified clerical pontifical contexts. -/
def majorSuperiorTrustRoute (religiousOrSocietyMember : Bool) (entrustedTrust : Bool) (designatedLocalOrPiousPurpose : Bool) (clericalPontificalInstituteOrSociety : Bool) : Bool :=
  (religiousOrSocietyMember && entrustedTrust && (!designatedLocalOrPiousPurpose) && clericalPontificalInstituteOrSociety)

/-- Sufficient local test: fixing clericalPontificalInstituteOrSociety = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem majorSuperiorTrustRoute_blocked (religiousOrSocietyMember : Bool) (entrustedTrust : Bool) (designatedLocalOrPiousPurpose : Bool) :
    majorSuperiorTrustRoute religiousOrSocietyMember entrustedTrust designatedLocalOrPiousPurpose false = false := by
  cases religiousOrSocietyMember <;> cases entrustedTrust <;> cases designatedLocalOrPiousPurpose <;> decide

/-- §3: other religious institute, proper Ordinary; remaining society cases require review. -/
def properOrdinaryTrustRoute (memberOtherReligiousInstitute : Bool) (entrustedTrust : Bool) (designatedLocalOrPiousPurpose : Bool) : Bool :=
  (memberOtherReligiousInstitute && entrustedTrust && (!designatedLocalOrPiousPurpose))

/-- Sufficient local test: fixing designatedLocalOrPiousPurpose = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem properOrdinaryTrustRoute_blocked (memberOtherReligiousInstitute : Bool) (entrustedTrust : Bool) :
    properOrdinaryTrustRoute memberOtherReligiousInstitute entrustedTrust true = false := by
  cases memberOtherReligiousInstitute <;> cases entrustedTrust <;> decide

end CanonLaw.BookV.Canon1302
