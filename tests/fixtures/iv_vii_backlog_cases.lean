import CanonLaw.BookIV.Canon1091
import CanonLaw.BookIV.Canon1145
import CanonLaw.BookIV.Canon849
import CanonLaw.BookIV.Canon919
import CanonLaw.BookIV.Canon924
import CanonLaw.BookIV.Canon961
import CanonLaw.BookIV.Canon967
import CanonLaw.BookVII.Canon1425
import CanonLaw.BookVII.Canon1433
import CanonLaw.BookVII.Canon1434
import CanonLaw.BookVII.Canon1448
import CanonLaw.BookVII.Canon1453
import CanonLaw.BookVII.Canon1462
import CanonLaw.BookVII.Canon1478
import CanonLaw.BookVII.Canon1484
import CanonLaw.BookVII.Canon1492
import CanonLaw.BookVII.Canon1496
import CanonLaw.BookVII.Canon1508
import CanonLaw.BookVII.Canon1548
import CanonLaw.BookVII.Canon1550
import CanonLaw.BookVII.Canon1557
import CanonLaw.BookVII.Canon1559
import CanonLaw.BookVII.Canon1596
import CanonLaw.BookVII.Canon1598
import CanonLaw.BookVII.Canon1608
import CanonLaw.BookVII.Canon1630
import CanonLaw.BookVII.Canon1637
import CanonLaw.BookVII.Canon1647
import CanonLaw.BookVII.Canon1650
import CanonLaw.BookVII.Canon1677
import CanonLaw.BookVII.Canon1723
import CanonLaw.BookVII.Canon1728
import CanonLaw.BookVII.Canon1730

example : CanonLaw.BookIV.Canon849.baptismWashingMatterFormGate false true true = false := by decide
example : CanonLaw.BookIV.Canon849.baptismWashingMatterFormGate true true true = true := by decide
example : CanonLaw.BookIV.Canon849.baptismSalvificNecessityDescription false true = true := by decide
example : CanonLaw.BookIV.Canon849.baptismCharacterConsequence false = false := by decide
example : CanonLaw.BookIV.Canon919.communionFastViolation 59 true false false = true := by decide
example : CanonLaw.BookIV.Canon919.communionFastViolation 60 true false false = false := by decide
example : CanonLaw.BookIV.Canon919.communionFastViolation 1 true true false = false := by decide
example : CanonLaw.BookIV.Canon919.communionFastViolation 1 true false true = false := by decide
example : CanonLaw.BookIV.Canon924.eucharisticBreadPrescription true false true = false := by decide
example : CanonLaw.BookIV.Canon924.eucharisticBreadPrescription true true true = true := by decide
example : CanonLaw.BookIV.Canon961.generalAbsolutionExceptionGate true true false false false false = true := by decide
example : CanonLaw.BookIV.Canon961.generalAbsolutionExceptionGate false false true true true true = false := by decide
example : CanonLaw.BookIV.Canon961.generalAbsolutionExceptionGate false false true true false false = false := by decide
example : CanonLaw.BookIV.Canon961.generalAbsolutionExceptionGate false false true true false true = true := by decide
example : CanonLaw.BookIV.Canon967.portableHabitualFacultyGate false true false true false = false := by decide
example : CanonLaw.BookIV.Canon967.portableHabitualFacultyGate false true false false true = false := by decide
example : CanonLaw.BookIV.Canon967.portableHabitualFacultyGate false false true false false = true := by decide
example : CanonLaw.BookIV.Canon1091.directConsanguinityInvalidity true = true := by decide
example : CanonLaw.BookIV.Canon1145.privateInterrogationValidityGate true = true := by decide
example : CanonLaw.BookIV.Canon1145.privateInterrogationLiceityGate true false = false := by decide
example : CanonLaw.BookIV.Canon1145.privateInterrogationLiceityGate true true = true := by decide
example : CanonLaw.BookIV.Canon1145.silenceNegativeResponse true false true = false := by decide
example : CanonLaw.BookIV.Canon1145.silenceNegativeResponse true true true = true := by decide
example : CanonLaw.BookVII.Canon1425.continuingSingleClericalJudgePermission true true true true false = false := by decide
example : CanonLaw.BookVII.Canon1425.continuingSingleClericalJudgePermission true false true true true = false := by decide
example : CanonLaw.BookVII.Canon1425.continuingSingleClericalJudgePermission true true true true true = true := by decide
example : CanonLaw.BookVII.Canon1433.uncitedOfficialActsNull true true false false true = true := by decide
example : CanonLaw.BookVII.Canon1433.uncitedOfficialActsNull true true false true true = false := by decide
example : CanonLaw.BookVII.Canon1433.uncitedOfficialActsNull true true false true false = true := by decide
example : CanonLaw.BookVII.Canon1433.uncitedOfficialActsNull true true true false false = false := by decide
example : CanonLaw.BookVII.Canon1434.officialHearingDuty true true true = false := by decide
example : CanonLaw.BookVII.Canon1434.officialHearingDuty true true false = true := by decide
example : CanonLaw.BookVII.Canon1448.kinshipRecusalDuty true false true 4 = true := by decide
example : CanonLaw.BookVII.Canon1448.kinshipRecusalDuty true false true 5 = false := by decide
example : CanonLaw.BookVII.Canon1448.kinshipRecusalDuty true true false 9 = true := by decide
example : CanonLaw.BookVII.Canon1453.secondInstanceTimeTarget 6 = true := by decide
example : CanonLaw.BookVII.Canon1453.secondInstanceTimeTarget 7 = false := by decide
example : CanonLaw.BookVII.Canon1462.latePeremptoryExceptionStillAdmissible true true = true := by decide
example : CanonLaw.BookVII.Canon1462.latePeremptoryExpensesDuty true true false = true := by decide
example : CanonLaw.BookVII.Canon1462.latePeremptoryExpensesDuty true true true = false := by decide
example : CanonLaw.BookVII.Canon1478.youngerMinorCuratorRoute true true 13 = true := by decide
example : CanonLaw.BookVII.Canon1478.youngerMinorCuratorRoute true true 14 = false := by decide
example : CanonLaw.BookVII.Canon1484.lateMandateActNoForce true false = true := by decide
example : CanonLaw.BookVII.Canon1484.lateMandateActNoForce true true = false := by decide
example : CanonLaw.BookVII.Canon1492.ordinaryActionExtinction true true true = false := by decide
example : CanonLaw.BookVII.Canon1496.sequestrationWith1498Exception true true true true false = true := by decide
example : CanonLaw.BookVII.Canon1496.sequestrationWith1498Exception true true true true true = false := by decide
example : CanonLaw.BookVII.Canon1508.petitionAttachmentDuty true true true true = false := by decide
example : CanonLaw.BookVII.Canon1508.petitionAttachmentDuty true true true false = true := by decide
example : CanonLaw.BookVII.Canon1548.ministerialOrProfessionalExemption true true false false = true := by decide
example : CanonLaw.BookVII.Canon1548.graveHarmResponseExemption false true false true = true := by decide
example : CanonLaw.BookVII.Canon1550.ordinaryWitnessExclusion 13 false = true := by decide
example : CanonLaw.BookVII.Canon1550.ordinaryWitnessExclusion 14 false = false := by decide
example : CanonLaw.BookVII.Canon1550.ordinaryWitnessExclusion 40 true = true := by decide
example : CanonLaw.BookVII.Canon1550.priestConfessionalTestimonyBar true true = true := by decide
example : CanonLaw.BookVII.Canon1550.confessionInformationEvidenceBar true = true := by decide
example : CanonLaw.BookVII.Canon1557.citedWitnessResponseCompliance true false true = true := by decide
example : CanonLaw.BookVII.Canon1557.citedWitnessResponseCompliance true false false = false := by decide
example : CanonLaw.BookVII.Canon1559.partyWitnessAttendanceWithSpecialLaw true false = false := by decide
example : CanonLaw.BookVII.Canon1596.interventionInterestRoleGate true false true = true := by decide
example : CanonLaw.BookVII.Canon1598.actDisclosureDuty true true true true false true = true := by decide
example : CanonLaw.BookVII.Canon1598.actDisclosureDuty true true true true true true = false := by decide
example : CanonLaw.BookVII.Canon1608.unprovenClaimDismissalDuty false false = true := by decide
example : CanonLaw.BookVII.Canon1608.unprovenClaimDismissalDuty false true = false := by decide
example : CanonLaw.BookVII.Canon1608.favorOfLawJudgmentDuty false true = true := by decide
example : CanonLaw.BookVII.Canon1630.appealIntroductionForumDeadlineGate true 15 = true := by decide
example : CanonLaw.BookVII.Canon1630.appealIntroductionForumDeadlineGate true 16 = false := by decide
example : CanonLaw.BookVII.Canon1630.appealIntroductionForumDeadlineGate false 1 = false := by decide
example : CanonLaw.BookVII.Canon1637.incidentalAppealExceptionToOrdinaryDeadline true 16 = false := by decide
example : CanonLaw.BookVII.Canon1647.restitutioInitialExecutionSuspension true true = false := by decide
example : CanonLaw.BookVII.Canon1647.restitutioInitialExecutionSuspension true false = true := by decide
example : CanonLaw.BookVII.Canon1650.provisionalExecutionAuthorityGate false true false true true = false := by decide
example : CanonLaw.BookVII.Canon1650.provisionalExecutionAuthorityGate false true true true true = true := by decide
example : CanonLaw.BookVII.Canon1677.marriageExaminationAttendanceRight false true false false = false := by decide
example : CanonLaw.BookVII.Canon1677.marriageUnpublishedActsInspectionRight false true false = true := by decide
example : CanonLaw.BookVII.Canon1723.appointedDefenseContinues true false = true := by decide
example : CanonLaw.BookVII.Canon1723.appointedDefenseContinues true true = false := by decide
example : CanonLaw.BookVII.Canon1728.accusedOathAdministrationBar true = true := by decide
example : CanonLaw.BookVII.Canon1730.deferredDamagesAdjudicationDuty true true true false = true := by decide
example : CanonLaw.BookVII.Canon1730.deferredDamagesAdjudicationDuty true true true true = false := by decide
