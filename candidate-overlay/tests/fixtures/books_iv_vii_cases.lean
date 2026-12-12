import CanonLaw.BookIV.Canon1018
import CanonLaw.BookIV.Canon1031
import CanonLaw.BookIV.Canon1044
import CanonLaw.BookIV.Canon1078
import CanonLaw.BookIV.Canon1105
import CanonLaw.BookIV.Canon1108
import CanonLaw.BookIV.Canon1112
import CanonLaw.BookIV.Canon1127
import CanonLaw.BookIV.Canon858
import CanonLaw.BookIV.Canon861
import CanonLaw.BookIV.Canon868
import CanonLaw.BookIV.Canon934
import CanonLaw.BookIV.Canon968
import CanonLaw.BookIV.Canon974
import CanonLaw.BookIV.Canon983
import CanonLaw.BookIV.Canon984
import CanonLaw.BookVII.Canon1600
import CanonLaw.BookVII.Canon1614
import CanonLaw.BookVII.Canon1620
import CanonLaw.BookVII.Canon1622
import CanonLaw.BookVII.Canon1645
import CanonLaw.BookVII.Canon1672
import CanonLaw.BookVII.Canon1683
import CanonLaw.BookVII.Canon1687
import CanonLaw.BookVII.Canon1734
import CanonLaw.BookVII.Canon1737

example : CanonLaw.BookIV.Canon868.ordinaryInfantBaptismLiceityConditions true false = false := by decide
example : CanonLaw.BookIV.Canon868.ordinaryInfantBaptismLiceityConditions true true = true := by decide
example : CanonLaw.BookIV.Canon868.deathException true true = true := by decide
example : CanonLaw.BookIV.Canon868.infantDeferralSubjectToExceptions true true true false = false := by decide
example : CanonLaw.BookIV.Canon868.infantDeferralSubjectToExceptions true true false false = true := by decide
example : CanonLaw.BookIV.Canon868.nonCatholicInfantExceptionalRoute true true false = false := by decide
example : CanonLaw.BookIV.Canon868.nonCatholicInfantExceptionalRoute true true true = true := by decide
example : CanonLaw.BookIV.Canon858.additionalFontAuthorizationGate true false true = false := by decide
example : CanonLaw.BookIV.Canon861.ordinaryBaptismMinister false false true = true := by decide
example : CanonLaw.BookIV.Canon934.optionalReservationPlace false true false = false := by decide
example : CanonLaw.BookIV.Canon934.mandatoryReservationPlace false true false = true := by decide
example : CanonLaw.BookIV.Canon968.religiousSuperiorConfessionFaculty true true true true = false := by decide
example : CanonLaw.BookIV.Canon974.grantingOrdinaryRevocationGlobal true true = true := by decide
example : CanonLaw.BookIV.Canon974.otherSuperiorRevocationRestricted true true false = false := by decide
example : CanonLaw.BookIV.Canon983.otherConfessionSecrecyDuty true true = true := by decide
example : CanonLaw.BookIV.Canon984.detrimentalKnowledgeUseBar true true true = true := by decide
example : CanonLaw.BookIV.Canon1018.administratorLetterCompetence false true false false false = false := by decide
example : CanonLaw.BookIV.Canon1018.administratorLetterCompetence false false false true true = true := by decide
example : CanonLaw.BookIV.Canon1031.ageDispensationReserved true = true := by decide
example : CanonLaw.BookIV.Canon1108.easternMarriageAssistantInvalidity true true = true := by decide
example : CanonLaw.BookIV.Canon1108.easternMarriageAssistantInvalidity false true = false := by decide
example : CanonLaw.BookIV.Canon1112.layAssistanceDelegationGate true true true true = true := by decide
example : CanonLaw.BookIV.Canon1112.easternLayDelegationBar true true = true := by decide
example : CanonLaw.BookIV.Canon1127.easternMixedMarriagePriestRequirement true false true = false := by decide
example : CanonLaw.BookIV.Canon1127.dispensedMarriagePublicFormValidityGate true false = false := by decide
example : CanonLaw.BookIV.Canon1105.proxyDesignationPersonalExerciseGate true false = false := by decide
example : CanonLaw.BookIV.Canon1105.unableToWriteMandateInvalidity true true false = true := by decide
example : CanonLaw.BookIV.Canon1044.publicApostasyHeresySchismExerciseIrregularity true false = false := by decide
example : CanonLaw.BookIV.Canon1078.ordersVowDispensationReserved false true = true := by decide
example : CanonLaw.BookVII.Canon1620.noPetitionOrRespondentNullity false true = true := by decide
example : CanonLaw.BookVII.Canon1620.unauthorizedRepresentationNullity true false = false := by decide
example : CanonLaw.BookVII.Canon1622.unsanatedActNullity true false = false := by decide
example : CanonLaw.BookVII.Canon1622.illegitimateJudgeNumberNullity true = true := by decide
example : CanonLaw.BookVII.Canon1614.sentenceForcePublicationGate false = false := by decide
example : CanonLaw.BookVII.Canon1620.defenseDenialIrremediableNullity true = true := by decide
example : CanonLaw.BookVII.Canon1645.falseProofRestitutionGround true false = false := by decide
example : CanonLaw.BookVII.Canon1600.publicCaseLateProofGate true true true true false = false := by decide
example : CanonLaw.BookVII.Canon1600.privateCaseLateProofGate true true false = false := by decide
example : CanonLaw.BookVII.Canon1672.marriageCelebrationForum false true = false := by decide
example : CanonLaw.BookVII.Canon1683.brieferProcessGate false true true true = true := by decide
example : CanonLaw.BookVII.Canon1687.brieferSentenceGate true true true true true false = false := by decide
example : CanonLaw.BookVII.Canon1687.ordinaryReferralDuty true false = true := by decide
example : CanonLaw.BookVII.Canon1687.manifestDilatoryAppealRejection true false = false := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 10 = true := by decide
example : CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 11 = false := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 15 = true := by decide
example : CanonLaw.BookVII.Canon1737.recourseTimeliness 16 = false := by decide
