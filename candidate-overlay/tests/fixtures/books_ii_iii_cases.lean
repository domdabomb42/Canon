import CanonLaw.BookII.Canon230
import CanonLaw.BookII.Canon296
import CanonLaw.BookII.Canon378
import CanonLaw.BookII.Canon399
import CanonLaw.BookII.Canon400
import CanonLaw.BookII.Canon401
import CanonLaw.BookII.Canon418
import CanonLaw.BookII.Canon450
import CanonLaw.BookII.Canon455
import CanonLaw.BookII.Canon463
import CanonLaw.BookII.Canon487
import CanonLaw.BookII.Canon490
import CanonLaw.BookII.Canon501
import CanonLaw.BookII.Canon508
import CanonLaw.BookII.Canon616
import CanonLaw.BookII.Canon638
import CanonLaw.BookII.Canon656
import CanonLaw.BookII.Canon658
import CanonLaw.BookII.Canon690
import CanonLaw.BookII.Canon694
import CanonLaw.BookII.Canon738
import CanonLaw.BookIII.Canon749
import CanonLaw.BookIII.Canon751
import CanonLaw.BookIII.Canon766
import CanonLaw.BookIII.Canon767
import CanonLaw.BookIII.Canon775
import CanonLaw.BookIII.Canon777
import CanonLaw.BookIII.Canon785
import CanonLaw.BookIII.Canon787
import CanonLaw.BookIII.Canon803
import CanonLaw.BookIII.Canon805
import CanonLaw.BookIII.Canon808
import CanonLaw.BookIII.Canon817
import CanonLaw.BookIII.Canon818
import CanonLaw.BookIII.Canon825
import CanonLaw.BookIII.Canon826
import CanonLaw.BookIII.Canon827
import CanonLaw.BookIII.Canon829
import CanonLaw.BookIII.Canon830
import CanonLaw.BookIII.Canon831
import CanonLaw.BookIII.Canon833

example : CanonLaw.BookII.Canon230.institutionAloneNoPayTitle true true = true := by decide
example : CanonLaw.BookII.Canon230.institutionAloneNoPayTitle true false = false := by decide
example : CanonLaw.BookII.Canon296.cooperationAgreementGate2023 true true false = false := by decide
example : CanonLaw.BookII.Canon296.cooperationAgreementGate2023 true true true = true := by decide
example : CanonLaw.BookII.Canon378.episcopalAgeQualification 34 = false := by decide
example : CanonLaw.BookII.Canon378.episcopalAgeQualification 35 = true := by decide
example : CanonLaw.BookII.Canon378.episcopalPriestlyServiceQualification 4 = false := by decide
example : CanonLaw.BookII.Canon378.episcopalPriestlyServiceQualification 5 = true := by decide
example : CanonLaw.BookII.Canon378.episcopalEducationQualification false true = true := by decide
example : CanonLaw.BookII.Canon399.quinquennialReportDuty true true true = false := by decide
example : CanonLaw.BookII.Canon399.quinquennialReportDuty true true false = true := by decide
example : CanonLaw.BookII.Canon400.adLiminaProxyRoute false true false false = false := by decide
example : CanonLaw.BookII.Canon400.adLiminaProxyRoute true false false true = true := by decide
example : CanonLaw.BookII.Canon401.graveCauseResignationRequest true true false = false := by decide
example : CanonLaw.BookII.Canon418.oldSeeVacantByTransfer true false = false := by decide
example : CanonLaw.BookII.Canon418.oldSeeVacantByTransfer true true = true := by decide
example : CanonLaw.BookII.Canon418.formerVicarPowerCeases true false true = false := by decide
example : CanonLaw.BookII.Canon418.formerVicarPowerCeases true false false = true := by decide
example : CanonLaw.BookII.Canon418.transferredBishopFullRemuneration true false = true := by decide
example : CanonLaw.BookII.Canon450.otherRiteDeliberativeVoteRoute true true false = false := by decide
example : CanonLaw.BookII.Canon450.otherRiteDeliberativeVoteRoute true true true = true := by decide
example : CanonLaw.BookII.Canon455.decreeVotingGate false false 12 12 = false := by decide
example : CanonLaw.BookII.Canon455.decreeVotingGate true false 6 9 = true := by decide
example : CanonLaw.BookII.Canon455.decreeVotingGate true false 5 9 = false := by decide
example : CanonLaw.BookII.Canon455.bindingDecreeGate true false true true = false := by decide
example : CanonLaw.BookII.Canon463.synodLaySelectionRoute true false false true = true := by decide
example : CanonLaw.BookII.Canon463.synodLaySelectionRoute true true false true = false := by decide
example : CanonLaw.BookII.Canon463.synodDeaneryPriestSelectionGate 1 false true = false := by decide
example : CanonLaw.BookII.Canon463.synodDeaneryPriestSelectionGate 1 true true = true := by decide
example : CanonLaw.BookII.Canon463.synodDeaneryPriestSelectionGate 0 true true = false := by decide
example : CanonLaw.BookII.Canon487.ordinaryArchiveEntryRoute false true false = false := by decide
example : CanonLaw.BookII.Canon487.ordinaryArchiveEntryRoute true false false = true := by decide
example : CanonLaw.BookII.Canon487.ordinaryArchiveEntryRoute false true true = true := by decide
example : CanonLaw.BookII.Canon490.vacantSecretArchiveAccess true false true = false := by decide
example : CanonLaw.BookII.Canon490.vacantSecretArchiveAccess true true false = false := by decide
example : CanonLaw.BookII.Canon490.vacantSecretArchiveAccess true true true = true := by decide
example : CanonLaw.BookII.Canon501.presbyteralCouncilRenewalDeadline 4 = false := by decide
example : CanonLaw.BookII.Canon501.presbyteralCouncilRenewalDeadline 5 = true := by decide
example : CanonLaw.BookII.Canon501.presbyteralCouncilDissolutionGate true false true false = false := by decide
example : CanonLaw.BookII.Canon501.presbyteralCouncilDissolutionGate true false true true = true := by decide
example : CanonLaw.BookII.Canon508.noChapterPenitentiaryAppointmentDuty true false = false := by decide
example : CanonLaw.BookII.Canon508.noChapterPenitentiaryAppointmentDuty true true = true := by decide
example : CanonLaw.BookII.Canon616.autonomousHouseSuppressionGate true true true = false := by decide
example : CanonLaw.BookII.Canon616.autonomousNunsMonasterySuppressionReserved true true = true := by decide
example : CanonLaw.BookII.Canon638.localOrdinaryWrittenConsentDuty true true = true := by decide
example : CanonLaw.BookII.Canon638.localOrdinaryWrittenConsentDuty true false = false := by decide
example : CanonLaw.BookII.Canon656.temporaryProfessionAgeGate 17 = false := by decide
example : CanonLaw.BookII.Canon656.temporaryProfessionAgeGate 18 = true := by decide
example : CanonLaw.BookII.Canon656.temporaryProfessionFreeExpressionGate true false true false = false := by decide
example : CanonLaw.BookII.Canon656.temporaryProfessionFreeExpressionGate true false false false = true := by decide
example : CanonLaw.BookII.Canon658.perpetualProfessionAgeGate 20 = false := by decide
example : CanonLaw.BookII.Canon658.perpetualProfessionAgeGate 21 = true := by decide
example : CanonLaw.BookII.Canon658.perpetualProfessionPriorDurationGate 2 false = false := by decide
example : CanonLaw.BookII.Canon658.perpetualProfessionPriorDurationGate 2 true = true := by decide
example : CanonLaw.BookII.Canon690.autonomousMonasteryReadmissionRoute true false true = false := by decide
example : CanonLaw.BookII.Canon694.automaticReligiousDismissalGround false false true 11 = false := by decide
example : CanonLaw.BookII.Canon694.automaticReligiousDismissalGround false false true 12 = true := by decide
example : CanonLaw.BookII.Canon694.automaticReligiousDismissalGround true false false 0 = true := by decide
example : CanonLaw.BookII.Canon738.societyInternalGovernanceDuty true false = false := by decide
example : CanonLaw.BookII.Canon738.societyInternalGovernanceDuty true true = true := by decide
example : CanonLaw.BookIII.Canon749.infallibleDefinitionNotEstablished false = true := by decide
example : CanonLaw.BookIII.Canon751.heresyClassification true false true = false := by decide
example : CanonLaw.BookIII.Canon766.layPreachingGate true true true true true true = false := by decide
example : CanonLaw.BookIII.Canon766.layPreachingGate true true true true true false = true := by decide
example : CanonLaw.BookIII.Canon767.homilyDuty true true true = false := by decide
example : CanonLaw.BookIII.Canon767.homilyDuty true true false = true := by decide
example : CanonLaw.BookIII.Canon767.weekdayHomilyRecommended true true = true := by decide
example : CanonLaw.BookIII.Canon775.conferenceCatechismGate true false = false := by decide
example : CanonLaw.BookIII.Canon775.conferenceCatechismGate true true = true := by decide
example : CanonLaw.BookIII.Canon777.accessibleCatechesisDuty true true false = false := by decide
example : CanonLaw.BookIII.Canon777.accessibleCatechesisDuty true true true = true := by decide
example : CanonLaw.BookIII.Canon785.missionaryDirectedFallback true false true = false := by decide
example : CanonLaw.BookIII.Canon785.missionaryDirectedFallback true true true = true := by decide
example : CanonLaw.BookIII.Canon787.baptismPreparationGate true false = false := by decide
example : CanonLaw.BookIII.Canon803.catholicSchoolRecognition false true false = true := by decide
example : CanonLaw.BookIII.Canon803.catholicNameGate false = false := by decide
example : CanonLaw.BookIII.Canon805.religionTeacherRemovalGate true true false = false := by decide
example : CanonLaw.BookIII.Canon808.catholicUniversityNameGate true = true := by decide
example : CanonLaw.BookIII.Canon817.canonicalDegreeGate false false = false := by decide
example : CanonLaw.BookIII.Canon817.canonicalDegreeGate false true = true := by decide
example : CanonLaw.BookIII.Canon818.specifiedUniversityNormsExtend true 811 = false := by decide
example : CanonLaw.BookIII.Canon818.specifiedUniversityNormsExtend true 812 = true := by decide
example : CanonLaw.BookIII.Canon825.scripturePublicationApprovalGate true false = true := by decide
example : CanonLaw.BookIII.Canon825.scriptureTranslationGate true false = false := by decide
example : CanonLaw.BookIII.Canon826.prayerBookPublicationGate true true false = false := by decide
example : CanonLaw.BookIII.Canon827.churchDistributionGate true true false true = true := by decide
example : CanonLaw.BookIII.Canon829.originalApprovalCarries true true = false := by decide
example : CanonLaw.BookIII.Canon830.ordinaryPublicationPermissionRoute true false true true true = false := by decide
example : CanonLaw.BookIII.Canon830.ordinaryPublicationPermissionRoute true true true true true = true := by decide
example : CanonLaw.BookIII.Canon831.hostilePeriodicalWritingGate true true true false = false := by decide
example : CanonLaw.BookIII.Canon833.rectorProfessionWitnessRoute false false true = false := by decide
example : CanonLaw.BookIII.Canon833.rectorProfessionWitnessRoute false true true = true := by decide
example : CanonLaw.BookIII.Canon833.universityTeacherProfessionDuty true true true = true := by decide
