import Std

namespace CanonLaw.BookII.Canon668

/- Canon 668: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §5: incapacity consequence. -/
def povertyActInvalid (professed : Bool) (fullyRenouncedByInstituteNature : Bool) (contraryToVowAct : Bool) : Bool :=
  (professed && fullyRenouncedByInstituteNature && contraryToVowAct)

/-- Sufficient local test: fixing contraryToVowAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem povertyActInvalid_blocked (professed : Bool) (fullyRenouncedByInstituteNature : Bool) :
    povertyActInvalid professed fullyRenouncedByInstituteNature false = false := by
  cases professed <;> cases fullyRenouncedByInstituteNature <;> decide

/-- [p1] Cede administration, disposition of use and revenue subject to constitutions. -/
def preProfessionGoodsAdministrationDuty (beforeFirstProfession : Bool) : Bool :=
  beforeFirstProfession

/-- [p1] Will valid also under civil law. -/
def prePerpetualProfessionWillDuty (beforePerpetualProfession : Bool) : Bool :=
  beforePerpetualProfession

/-- [p2] Change dispositions; permission for other temporal acts distinct. -/
def religiousGoodsDispositionChangeGate (justCause : Bool) (competentSuperiorPermission : Bool) : Bool :=
  (justCause && competentSuperiorPermission)

/-- Sufficient local test: fixing competentSuperiorPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousGoodsDispositionChangeGate_blocked (justCause : Bool) :
    religiousGoodsDispositionChangeGate justCause false = false := by
  cases justCause <;> decide

/-- [p3] Acquired for institute. -/
def religiousEarningsInstituteAcquisition (religiousMember : Bool) (personalEffortOrInstituteReason : Bool) : Bool :=
  (religiousMember && personalEffortOrInstituteReason)

/-- Sufficient local test: fixing personalEffortOrInstituteReason = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousEarningsInstituteAcquisition_blocked (religiousMember : Bool) :
    religiousEarningsInstituteAcquisition religiousMember false = false := by
  cases religiousMember <;> decide

/-- [p3] Default rule with proper-law exception. -/
def religiousPensionInstituteAcquisition (religiousMember : Bool) (pensionSubsidyOrInsurance : Bool) (properLawOtherwise : Bool) : Bool :=
  (religiousMember && pensionSubsidyOrInsurance && (!properLawOtherwise))

/-- Sufficient local test: fixing properLawOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousPensionInstituteAcquisition_blocked (religiousMember : Bool) (pensionSubsidyOrInsurance : Bool) :
    religiousPensionInstituteAcquisition religiousMember pensionSubsidyOrInsurance true = false := by
  cases religiousMember <;> cases pensionSubsidyOrInsurance <;> decide

/-- [p4] Renunciation effective from profession; civil-law form insofar possible. -/
def requiredRenunciationEffect (renunciationRequiredByInstitute : Bool) (madeBeforePerpetualProfession : Bool) (perpetualProfessionOccurred : Bool) : Bool :=
  (renunciationRequiredByInstitute && madeBeforePerpetualProfession && perpetualProfessionOccurred)

/-- Sufficient local test: fixing perpetualProfessionOccurred = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem requiredRenunciationEffect_blocked (renunciationRequiredByInstitute : Bool) (madeBeforePerpetualProfession : Bool) :
    requiredRenunciationEffect renunciationRequiredByInstitute madeBeforePerpetualProfession false = false := by
  cases renunciationRequiredByInstitute <;> cases madeBeforePerpetualProfession <;> decide

/-- [p5] Loss of capacity to acquire/possess; contrary acts invalid. -/
def fullRenunciationCapacityLoss (professedReligious : Bool) (fullRenunciationByNatureOfInstitute : Bool) : Bool :=
  (professedReligious && fullRenunciationByNatureOfInstitute)

/-- Sufficient local test: fixing fullRenunciationByNatureOfInstitute = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fullRenunciationCapacityLoss_blocked (professedReligious : Bool) :
    fullRenunciationCapacityLoss professedReligious false = false := by
  cases professedReligious <;> decide

end CanonLaw.BookII.Canon668
