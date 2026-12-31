import CanonLaw.Stage4.Eucharist
import CanonLaw.Stage4.ParochialMinistry
import CanonLaw.Stage4.PenalLaw
import CanonLaw.Stage4.Matrimony
import CanonLaw.Stage4.BookIVSubstantive
import CanonLaw.BookVII.Canon1507

example (c : CanonLaw.Stage4.PenalLaw.OriginalLibertyCaseByCanon1375)
    (interference : CanonLaw.Stage4.PenalLaw.OriginalLibertyInterferenceByCanon1375 c)
    (reviewed : c.reviewedGeneralPenaltyConditions c.offender c.delict) :
    CanonLaw.Stage4.PenalLaw.OriginalJustPenaltyPermittedByCanon1375 c :=
  CanonLaw.Stage4.PenalLaw.canon1375_1983_listed_interference_permits_just_penalty
    c interference reviewed

example (a : CanonLaw.Stage4.ParochialMinistry.ParishAdministration)
    (rule : CanonLaw.Stage4.ParochialMinistry.ParishFundOfferingByCanon531 a)
    (function : a.parochialFunctionPerformedByAnother)
    (offering : a.offeringReceivedForFunction)
    (noClearContraryIntent : Not a.contraryOffererIntentionClear) :
    a.offeringCarriedIntoParishFund :=
  rule (And.intro function (And.intro offering noClearContraryIntent))

example (e : CanonLaw.Stage4.Eucharist.EucharisticDiscipline)
    (rule : CanonLaw.Stage4.Eucharist.DailyChurchAccessByCanon937 e)
    (noGraveReason : Not e.graveReasonPreventsDailyOpening) :
    e.reservedChurchOpenSeveralHoursDaily /\ e.reservedChurchOpenToFaithful /\
      e.faithfulCanPrayBeforeReservedSacrament :=
  CanonLaw.Stage4.Eucharist.canon937_faithful_have_daily_prayer_access_unless_grave_reason
    e rule noGraveReason

example (m : CanonLaw.Stage4.Matrimony.EmergencyMarriageDispensationCase)
    (rule : CanonLaw.Stage4.Matrimony.EmergencyDispensationByCanon1079p1 m)
    (faculty : m.localOrdinaryHasCanon1079p1ImpedimentFaculty) :
    Not m.impedimentArisesFromPresbyterate :=
  CanonLaw.Stage4.BookIVSubstantive.canon1079p1_presbyterate_impediment_is_excluded_from_local_ordinary_faculty
    m rule faculty

example (m : CanonLaw.Stage4.Matrimony.EmergencyMarriageDispensationCase)
    (rule : CanonLaw.Stage4.Matrimony.EmergencyDispensationByCanon1079p2 m)
    (notPastor : Not m.ministerIsParishPastor)
    (notDelegated : Not m.ministerIsProperlyDelegatedSacredMinister)
    (notAssistant : Not m.ministerIsPriestOrDeaconAssistingUnderCanon1116p2) :
    Not m.ministerHasCanon1079p2FormFaculty :=
  CanonLaw.Stage4.BookIVSubstantive.canon1079p2_missing_all_source_named_ministers_blocks_faculty
    m rule notPastor notDelegated notAssistant

example (m : CanonLaw.Stage4.Matrimony.EmergencyMarriageDispensationCase)
    (rule : CanonLaw.Stage4.Matrimony.OrdinaryReachabilityByCanon1079p4 m)
    (danger : m.urgentDangerOfDeath)
    (scope : Or m.partyIsLocalOrdinarySubject m.partyActuallyPresentInOrdinaryTerritory)
    (communication : m.communicationOnlyByTelegraphOrTelephone) :
    m.localOrdinaryCannotBeReached :=
  CanonLaw.Stage4.Matrimony.canon1079p4_telegraph_rule_derives_unreachability_in_case_scope
    m rule danger scope communication

example :
    CanonLaw.BookVII.Canon1507.writtenOrAppearanceChoiceDuty true true false = true := by
  decide

example :
    CanonLaw.BookVII.Canon1507.appearanceRecordDuty true true = true := by
  decide
