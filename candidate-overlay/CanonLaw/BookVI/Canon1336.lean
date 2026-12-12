import Std

namespace CanonLaw.BookVI.Canon1336

/- Canon 1336: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: duration classes; specific sanction authority separately. -/
def expiatoryDurationClass (perpetual : Bool) (determined : Bool) (indeterminate : Bool) : Bool :=
  (perpetual || determined || indeterminate)

/-- Sufficient local test: fixing indeterminate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expiatoryDurationClass_sufficient (perpetual : Bool) (determined : Bool) :
    expiatoryDurationClass perpetual determined true = true := by
  cases perpetual <;> cases determined <;> decide

/-- Expiatory order category; c.1337 conditions separate. -/
def residenceOrderCategory (orderToReside : Bool) : Bool :=
  orderToReside

/-- Monetary order under conference norms. -/
def monetaryOrderCategory (fineOrChurchPurposeSum : Bool) (conferenceNormsObserved : Bool) : Bool :=
  (fineOrChurchPurposeSum && conferenceNormsObserved)

/-- Sufficient local test: fixing conferenceNormsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem monetaryOrderCategory_blocked (fineOrChurchPurposeSum : Bool) :
    monetaryOrderCategory fineOrChurchPurposeSum false = false := by
  cases fineOrChurchPurposeSum <;> decide

/-- Residence prohibition category. -/
def residenceProhibitionCategory (prohibitionOfResidence : Bool) : Bool :=
  prohibitionOfResidence

/-- May be geographically or functionally limited. -/
def officeExerciseProhibitionCategory (prohibitionOfOfficeExercise : Bool) : Bool :=
  prohibitionOfOfficeExercise

/-- Not deprivation of order. -/
def orderExerciseProhibitionCategory (prohibitionOfOrderActs : Bool) : Bool :=
  prohibitionOfOrderActs

/-- Not automatic invalidity. -/
def governanceProhibitionCategory (prohibitionOfGovernanceActs : Bool) : Bool :=
  prohibitionOfGovernanceActs

/-- Use restriction distinct from deprivation. -/
def rightPrivilegeInsigniaProhibitionCategory (prohibitionOfRightPrivilegeInsigniaOrTitleUse : Bool) : Bool :=
  prohibitionOfRightPrivilegeInsigniaOrTitleUse

/-- Active/passive electoral voice or ecclesial voting restriction. -/
def voteProhibitionCategory (prohibitionOfElectionVoiceOrCouncilVote : Bool) : Bool :=
  prohibitionOfElectionVoiceOrCouncilVote

/-- Dress restriction category. -/
def dressProhibitionCategory (prohibitionOfEcclesiasticalOrReligiousDress : Bool) : Bool :=
  prohibitionOfEcclesiasticalOrReligiousDress

/-- May be total or partial. -/
def officeDeprivationCategory (deprivationOfOfficeOrFunction : Bool) : Bool :=
  deprivationOfOfficeOrFunction

/-- Faculty deprivation distinct from order deprivation. -/
def facultyDeprivationCategory (deprivationOfConfessionOrPreachingFaculty : Bool) : Bool :=
  deprivationOfConfessionOrPreachingFaculty

/-- Delegated power specifically listed. -/
def delegatedGovernanceDeprivationCategory (deprivationOfDelegatedGovernance : Bool) : Bool :=
  deprivationOfDelegatedGovernance

/-- Deprivation distinct from exercise prohibition. -/
def rightPrivilegeDeprivationCategory (deprivationOfRightPrivilegeInsigniaOrTitle : Bool) : Bool :=
  deprivationOfRightPrivilegeInsigniaOrTitle

/-- Total or partial remuneration deprivation, preserve c.1350 §1. -/
def remunerationDeprivationGate (deprivationOfEcclesiasticalRemuneration : Bool) (conferenceNormsObserved : Bool) (supportProtectedUnder1350 : Bool) : Bool :=
  (deprivationOfEcclesiasticalRemuneration && conferenceNormsObserved && supportProtectedUnder1350)

/-- Sufficient local test: fixing supportProtectedUnder1350 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem remunerationDeprivationGate_blocked (deprivationOfEcclesiasticalRemuneration : Bool) (conferenceNormsObserved : Bool) :
    remunerationDeprivationGate deprivationOfEcclesiasticalRemuneration conferenceNormsObserved false = false := by
  cases deprivationOfEcclesiasticalRemuneration <;> cases conferenceNormsObserved <;> decide

/-- Expiatory sanction category, competence separately determined. -/
def dismissalPenaltyCategory (dismissalFromClericalState : Bool) : Bool :=
  dismissalFromClericalState

end CanonLaw.BookVI.Canon1336
