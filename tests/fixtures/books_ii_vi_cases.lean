import CanonLaw.BookII.Canon525
import CanonLaw.BookII.Canon695
import CanonLaw.BookVI.Canon1321
import CanonLaw.BookVI.Canon1323
import CanonLaw.BookVI.Canon1324
import CanonLaw.BookVI.Canon1331
import CanonLaw.BookVI.Canon1333
import CanonLaw.BookVI.Canon1335
import CanonLaw.BookVI.Canon1336
import CanonLaw.BookVI.Canon1338
import CanonLaw.BookVI.Canon1342
import CanonLaw.BookVI.Canon1344
import CanonLaw.BookVI.Canon1347
import CanonLaw.BookVI.Canon1355
import CanonLaw.BookVI.Canon1358
import CanonLaw.BookVI.Canon1362
import CanonLaw.BookVI.Canon1398

example : CanonLaw.BookII.Canon525.temporaryGovernorAppointmentGate true true false = false := by decide
example : CanonLaw.BookII.Canon525.temporaryGovernorAppointmentGate true true true = true := by decide
example : CanonLaw.BookII.Canon525.temporaryGovernorInstitutionGate true true true = true := by decide
example : CanonLaw.BookII.Canon525.temporaryGovernorInstitutionGate true true false = false := by decide
example : CanonLaw.BookII.Canon695.revisedMandatoryDismissalGround true false false true true = false := by decide
example : CanonLaw.BookII.Canon695.revisedMandatoryDismissalGround false true false false true = true := by decide
example : CanonLaw.BookII.Canon695.revisedMandatoryDismissalGround false false true true false = true := by decide
example : CanonLaw.BookII.Canon695.revisedDismissalExceptionCategory false false = false := by decide
example : CanonLaw.BookII.Canon695.revisedDismissalExceptionCategory true false = true := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 15 = true := by decide
example : CanonLaw.BookVI.Canon1323.ageExemption 16 = false := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 16 = true := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 17 = true := by decide
example : CanonLaw.BookVI.Canon1324.minorMitigation 18 = false := by decide
example : CanonLaw.BookVI.Canon1324.automaticPenaltyExcluded true = true := by decide
example : CanonLaw.BookVI.Canon1321.negligencePunishmentBar true false = true := by decide
example : CanonLaw.BookVI.Canon1321.negligencePunishmentBar true true = false := by decide
example : CanonLaw.BookVI.Canon1331.governanceExerciseBar true true = true := by decide
example : CanonLaw.BookVI.Canon1331.governanceInvalidity false true = false := by decide
example : CanonLaw.BookVI.Canon1331.governanceInvalidity true true = true := by decide
example : CanonLaw.BookVI.Canon1331.removeOrSuspendLiturgicalActionDuty true true false = false := by decide
example : CanonLaw.BookVI.Canon1331.removeOrSuspendLiturgicalActionDuty true true true = true := by decide
example : CanonLaw.BookVI.Canon1333.residenceRightExclusion true = true := by decide
example : CanonLaw.BookVI.Canon1333.automaticSuspensionGoodsExclusion true true = true := by decide
example : CanonLaw.BookVI.Canon1333.automaticSuspensionGoodsExclusion false true = false := by decide
example : CanonLaw.BookVI.Canon1333.unlawfulBenefitRestitutionDuty true true = true := by decide
example : CanonLaw.BookVI.Canon1335.undeclaredCensureRequestException true true true = true := by decide
example : CanonLaw.BookVI.Canon1335.undeclaredCensureRequestException false true true = false := by decide
example : CanonLaw.BookVI.Canon1335.requestLawfulness true false = false := by decide
example : CanonLaw.BookVI.Canon1335.deathCensureException true true = true := by decide
example : CanonLaw.BookVI.Canon1336.monetaryOrderCategory true false = false := by decide
example : CanonLaw.BookVI.Canon1336.remunerationDeprivationGate true true false = false := by decide
example : CanonLaw.BookVI.Canon1336.remunerationDeprivationGate true true true = true := by decide
example : CanonLaw.BookVI.Canon1338.prohibitionDoesNotNullifyBy1338 true = true := by decide
example : CanonLaw.BookVI.Canon1342.extraJudicialPenaltyNecessaryGate true false true true = false := by decide
example : CanonLaw.BookVI.Canon1342.extraJudicialPenaltyNecessaryGate true true true true = true := by decide
example : CanonLaw.BookVI.Canon1344.bothPenaltiesDuty true true true = false := by decide
example : CanonLaw.BookVI.Canon1344.bothPenaltiesDuty true true false = true := by decide
example : CanonLaw.BookVI.Canon1347.contemptPurgedGate true false true = true := by decide
example : CanonLaw.BookVI.Canon1358.censureRemissionGate true false = false := by decide
example : CanonLaw.BookVI.Canon1355.imposedDeclaredLawPenaltyRemissionOrigin true true false true = false := by decide
example : CanonLaw.BookVI.Canon1355.imposedDeclaredLawPenaltyRemissionLocal true true true true false true = true := by decide
example : CanonLaw.BookVI.Canon1362.ordinaryActionPrescriptionGate true 2 = false := by decide
example : CanonLaw.BookVI.Canon1362.ordinaryActionPrescriptionGate true 3 = true := by decide
example : CanonLaw.BookVI.Canon1362.sevenYearActionPrescription true true 6 = false := by decide
example : CanonLaw.BookVI.Canon1362.sevenYearActionPrescription true true 7 = true := by decide
example : CanonLaw.BookVI.Canon1362.sevenYearActionPrescription true false 20 = false := by decide
example : CanonLaw.BookVI.Canon1362.twentyYearActionPrescription true true 19 = false := by decide
example : CanonLaw.BookVI.Canon1362.twentyYearActionPrescription true true 20 = true := by decide
example : CanonLaw.BookVI.Canon1362.prescriptionResumeGate true false true = true := by decide
example : CanonLaw.BookVI.Canon1362.prescriptionResumeGate true false false = false := by decide
example : CanonLaw.BookVI.Canon1398.protectedOffenceDismissalGate true false = false := by decide
example : CanonLaw.BookVI.Canon1398.protectedOffenceDismissalGate true true = true := by decide
