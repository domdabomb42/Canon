import Std

namespace CanonLaw.BookV.Canon1292

/- Canon 1292: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: additional Holy See permission validity requirement. -/
def holySeeAlienationPermissionRequired (aboveMaximum : Bool) (votiveGift : Bool) (artisticHistoricalPrecious : Bool) : Bool :=
  (aboveMaximum || votiveGift || artisticHistoricalPrecious)

/-- Sufficient local test: fixing artisticHistoricalPrecious = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem holySeeAlienationPermissionRequired_sufficient (aboveMaximum : Bool) (votiveGift : Bool) :
    holySeeAlienationPermissionRequired aboveMaximum votiveGift true = true := by
  cases aboveMaximum <;> cases votiveGift <;> decide

/-- §1: authority determined by statutes; not actual permission. -/
def statutoryAuthorityRoute (withinRegionalValueBand : Bool) (notSubjectToDiocesanBishop : Bool) (no638Exception : Bool) : Bool :=
  (withinRegionalValueBand && notSubjectToDiocesanBishop && no638Exception)

/-- Sufficient local test: fixing no638Exception = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem statutoryAuthorityRoute_blocked (withinRegionalValueBand : Bool) (notSubjectToDiocesanBishop : Bool) :
    statutoryAuthorityRoute withinRegionalValueBand notSubjectToDiocesanBishop false = false := by
  cases withinRegionalValueBand <;> cases notSubjectToDiocesanBishop <;> decide

/-- §1: three consent groups, no substitution by consultation. -/
def diocesanAlienationConsentGate (withinRegionalValueBand : Bool) (subjectToDiocesanBishop : Bool) (no638Exception : Bool) (financeCouncilConsent : Bool) (consultorsConsent : Bool) (interestedPartiesConsent : Bool) : Bool :=
  (withinRegionalValueBand && subjectToDiocesanBishop && no638Exception && financeCouncilConsent && consultorsConsent && interestedPartiesConsent)

/-- Sufficient local test: fixing interestedPartiesConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanAlienationConsentGate_blocked (withinRegionalValueBand : Bool) (subjectToDiocesanBishop : Bool) (no638Exception : Bool) (financeCouncilConsent : Bool) (consultorsConsent : Bool) :
    diocesanAlienationConsentGate withinRegionalValueBand subjectToDiocesanBishop no638Exception financeCouncilConsent consultorsConsent false = false := by
  cases withinRegionalValueBand <;> cases subjectToDiocesanBishop <;> cases no638Exception <;> cases financeCouncilConsent <;> cases consultorsConsent <;> decide

/-- §1: same consents for diocesan assets. -/
def bishopOwnDioceseConsentGate (diocesanProperty : Bool) (financeCouncilConsent : Bool) (consultorsConsent : Bool) (interestedPartiesConsent : Bool) : Bool :=
  (diocesanProperty && financeCouncilConsent && consultorsConsent && interestedPartiesConsent)

/-- Sufficient local test: fixing interestedPartiesConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopOwnDioceseConsentGate_blocked (diocesanProperty : Bool) (financeCouncilConsent : Bool) (consultorsConsent : Bool) :
    bishopOwnDioceseConsentGate diocesanProperty financeCouncilConsent consultorsConsent false = false := by
  cases diocesanProperty <;> cases financeCouncilConsent <;> cases consultorsConsent <;> decide

/-- §3: defect invalidates permission, not independently every transfer. -/
def divisiblePropertyPermissionInvalidity (divisibleProperty : Bool) (previouslyAlienatedPartsOmitted : Bool) : Bool :=
  (divisibleProperty && previouslyAlienatedPartsOmitted)

/-- Sufficient local test: fixing previouslyAlienatedPartsOmitted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem divisiblePropertyPermissionInvalidity_blocked (divisibleProperty : Bool) :
    divisiblePropertyPermissionInvalidity divisibleProperty false = false := by
  cases divisibleProperty <;> decide

/-- §4: prerequisites for advice or consent; invalidity not inferred. -/
def uninformedAdviceConsentBar (participantInAdviceOrConsent : Bool) (informedFinancialState : Bool) (informedPriorAlienations : Bool) : Bool :=
  (participantInAdviceOrConsent && (!(informedFinancialState && informedPriorAlienations)))

/-- Sufficient local test: fixing participantInAdviceOrConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem uninformedAdviceConsentBar_blocked (informedFinancialState : Bool) (informedPriorAlienations : Bool) :
    uninformedAdviceConsentBar false informedFinancialState informedPriorAlienations = false := by
  cases informedFinancialState <;> cases informedPriorAlienations <;> decide

/-- Sufficient local test: fixing participantInAdviceOrConsent = true, informedPriorAlienations = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem uninformedAdviceConsentBar_sufficient (informedFinancialState : Bool) :
    uninformedAdviceConsentBar true informedFinancialState false = true := by
  cases informedFinancialState <;> decide

end CanonLaw.BookV.Canon1292
