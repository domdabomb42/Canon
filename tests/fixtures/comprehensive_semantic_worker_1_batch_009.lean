import CanonLaw.Stage4.FaithfulRights
import CanonLaw.Stage4.SeminaryFormation

-- CIC:220:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c220_actual_illegitimate_reputational_harm_violation
    (c : ReputationAndPrivacy)
    (person : c.recognizedPersonAt c.person c.actionAt)
    (reputation : c.goodReputationBeforeAction c.person c.action c.actionAt)
    (illegitimate : c.reputationalHarmIllegitimate c.action c.actor c.person c.actionAt)
    (actual : c.facts.facts.eventOccurred c.action c.actionAt)
    (timely : c.actionAt.tick <= c.assessedAt.tick)
    (harm : c.harmsReputation c.action c.actor c.person) :
    And (GoodReputationProtectionByCanon220 c) (ActualReputationalViolationByCanon220 c) :=
  ⟨⟨person, reputation⟩, illegitimate_reputational_harm_is_excluded c ⟨person, reputation⟩ illegitimate, ⟨actual, timely⟩, harm⟩
#print axioms worker1_c220_actual_illegitimate_reputational_harm_violation

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c220_privacy_protection_independent_of_reputation
    (c : ReputationAndPrivacy)
    (person : c.recognizedPersonAt c.person c.actionAt)
    (_noReputation : Not (c.goodReputationBeforeAction c.person c.action c.actionAt))
    (actual : c.facts.facts.eventOccurred c.action c.actionAt)
    (timely : c.actionAt.tick <= c.assessedAt.tick)
    (injury : c.injuresPrivacyProtectionRight c.action c.actor c.person c.actionAt) :
    And (PrivacyRightByCanon220 c) (ActualPrivacyViolationByCanon220 c) :=
  ⟨person, person, ⟨actual, timely⟩, injury⟩
#print axioms worker1_c220_privacy_protection_independent_of_reputation

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c220_harm_without_illegitimacy_not_proven_violation
    (c : ReputationAndPrivacy)
    (protection : GoodReputationProtectionByCanon220 c)
    (actual : ActualActionByCanon220 c)
    (_harm : c.harmsReputation c.action c.actor c.person)
    (noIllegitimacy : Not (c.reputationalHarmIllegitimate c.action c.actor c.person c.actionAt)) :
    And (GoodReputationProtectionByCanon220 c) (Not (ActualReputationalViolationByCanon220 c)) :=
  ⟨protection, fun h => noIllegitimacy h.1.2⟩
#print axioms worker1_c220_harm_without_illegitimacy_not_proven_violation

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c220_future_action_not_actual_violation
    (c : ReputationAndPrivacy) (future : c.assessedAt.tick < c.actionAt.tick) :
    And (Not (ActualReputationalViolationByCanon220 c)) (Not (ActualPrivacyViolationByCanon220 c)) :=
  ⟨fun h => Nat.not_lt_of_ge h.2.1.2 future, fun h => Nat.not_lt_of_ge h.2.1.2 future⟩
#print axioms worker1_c220_future_action_not_actual_violation

-- CIC:221:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p1_both_permissions_without_actual_exercise
    (c : CanonicalRightVindicationCase)
    (right : VindicationByCanon221p1 c)
    (forum : CompetentForumByCanon221p1 c)
    (v : c.vindicationAccordingToLaw c.proposedAct c.baptismalPerson.person c.forum c.right c.baptismalPerson.assessedAt)
    (d : c.defenseAccordingToLaw c.proposedAct c.baptismalPerson.person c.forum c.right c.baptismalPerson.assessedAt)
    (absent : Not (c.baptismalPerson.facts.facts.eventOccurred c.proposedAct c.baptismalPerson.assessedAt)) :
    And (And (LawfulVindicationPermittedByCanon221p1 c) (LawfulDefensePermittedByCanon221p1 c))
      (And (Not (ActualLawfulVindicationByCanon221p1 c)) (Not (ActualLawfulDefenseByCanon221p1 c))) :=
  And.intro (canon221p1_faithful_has_right_to_lawful_vindication_and_defense c right forum v d)
    (And.intro (fun h => absent h.2.1) (fun h => absent h.2.1))
#print axioms worker1_c221p1_both_permissions_without_actual_exercise

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p1_vindication_independent_of_defense_classification
    (c : CanonicalRightVindicationCase)
    (right : VindicationByCanon221p1 c)
    (forum : CompetentForumByCanon221p1 c)
    (v : c.vindicationAccordingToLaw c.proposedAct c.baptismalPerson.person c.forum c.right c.baptismalPerson.assessedAt)
    (noDefense : Not (c.defenseAccordingToLaw c.proposedAct c.baptismalPerson.person c.forum c.right c.baptismalPerson.assessedAt)) :
    And (LawfulVindicationPermittedByCanon221p1 c) (Not (LawfulDefensePermittedByCanon221p1 c)) :=
  And.intro (And.intro right (And.intro forum v)) (fun h => noDefense h.2.2)
#print axioms worker1_c221p1_vindication_independent_of_defense_classification

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p1_incompetent_forum_blocks_route_preserves_right
    (c : CanonicalRightVindicationCase)
    (right : VindicationByCanon221p1 c)
    (noForum : Not (CompetentForumByCanon221p1 c)) :
    And (VindicationByCanon221p1 c)
      (And (Not (LawfulVindicationPermittedByCanon221p1 c)) (Not (LawfulDefensePermittedByCanon221p1 c))) :=
  And.intro right (And.intro (fun h => noForum h.2.1) (fun h => noForum h.2.1))
#print axioms worker1_c221p1_incompetent_forum_blocks_route_preserves_right

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p1_no_possessed_right_blocks_permission
    (c : CanonicalRightVindicationCase)
    (noRight : Not (c.rightPossessedInChurch c.baptismalPerson.person c.baptismalPerson.church c.right c.baptismalPerson.assessedAt)) :
    And (Not (LawfulVindicationPermittedByCanon221p1 c)) (Not (LawfulDefensePermittedByCanon221p1 c)) :=
  And.intro (fun h => noRight h.1.2) (fun h => noRight h.1.2)
#print axioms worker1_c221p1_no_possessed_right_blocks_permission

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p1_actual_lawful_exercise_identified
    (c : CanonicalRightVindicationCase)
    (v : LawfulVindicationPermittedByCanon221p1 c)
    (d : LawfulDefensePermittedByCanon221p1 c)
    (actual : c.baptismalPerson.facts.facts.eventOccurred c.proposedAct c.baptismalPerson.assessedAt)
    (actualV : c.actuallyVindicatesRight c.proposedAct c.baptismalPerson.person c.forum c.right)
    (actualD : c.actuallyDefendsRight c.proposedAct c.baptismalPerson.person c.forum c.right) :
    And (ActualLawfulVindicationByCanon221p1 c) (ActualLawfulDefenseByCanon221p1 c) :=
  And.intro (And.intro v (And.intro actual actualV)) (And.intro d (And.intro actual actualD))
#print axioms worker1_c221p1_actual_lawful_exercise_identified


-- CIC:221:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c221p2_entitlement_without_actual_judgment
    (c : CanonicalJudgmentCase)
    (faithful : ChristianFaithfulByCanon204 c.baptismalPerson)
    (occurred : c.baptismalPerson.facts.facts.eventOccurred c.summons c.summonsAt)
    (timely : c.summonsAt.tick <= c.baptismalPerson.assessedAt.tick)
    (competent : c.authorityCompetentToSummon c.summoningAuthority c.trial c.baptismalPerson.person c.summonsAt)
    (summoned : c.summonedToTrial c.summons c.summoningAuthority c.baptismalPerson.person c.trial c.summonsAt)
    (absent : Not (c.baptismalPerson.facts.facts.eventOccurred c.judgment c.judgmentAt)) :
    And (JudgmentByCanon221p2 c) (Not (JudgmentRightObservedByCanon221p2 c)) :=
  And.intro (And.intro faithful (And.intro occurred (And.intro timely (And.intro competent summoned))))
    (fun h => absent h.2.1.1)
#print axioms worker1_c221p2_entitlement_without_actual_judgment

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p2_same_trial_law_equity_observance
    (c : CanonicalJudgmentCase)
    (right : JudgmentByCanon221p2 c)
    (actual : ActualJudgmentByCanon221p2 c)
    (law : c.legalPrescriptsObserved c.judgment c.trial c.baptismalPerson.person c.judgmentAt)
    (equity : c.legalPrescriptsAppliedWithEquity c.judgment c.trial c.baptismalPerson.person c.judgmentAt) :
    JudgmentRightObservedByCanon221p2 c :=
  actual_judgment_observes_right_when_law_and_equity_applied c right actual law equity
#print axioms worker1_c221p2_same_trial_law_equity_observance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p2_law_without_equity_not_observance
    (c : CanonicalJudgmentCase)
    (right : JudgmentByCanon221p2 c)
    (_actual : ActualJudgmentByCanon221p2 c)
    (_law : c.legalPrescriptsObserved c.judgment c.trial c.baptismalPerson.person c.judgmentAt)
    (noEquity : Not (c.legalPrescriptsAppliedWithEquity c.judgment c.trial c.baptismalPerson.person c.judgmentAt)) :
    And (JudgmentByCanon221p2 c) (Not (JudgmentRightObservedByCanon221p2 c)) :=
  And.intro right (fun h => noEquity h.2.2.2)
#print axioms worker1_c221p2_law_without_equity_not_observance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p2_incompetent_authority_blocks_summons_route
    (c : CanonicalJudgmentCase)
    (noCompetence : Not (c.authorityCompetentToSummon c.summoningAuthority c.trial c.baptismalPerson.person c.summonsAt)) :
    Not (JudgmentByCanon221p2 c) :=
  fun h => noCompetence h.2.2.2.1
#print axioms worker1_c221p2_incompetent_authority_blocks_summons_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p2_hypothetical_summons_not_entitlement_route
    (c : CanonicalJudgmentCase)
    (absent : Not (c.baptismalPerson.facts.facts.eventOccurred c.summons c.summonsAt)) :
    Not (JudgmentByCanon221p2 c) :=
  fun h => absent h.2.1
#print axioms worker1_c221p2_hypothetical_summons_not_entitlement_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p2_other_trial_judgment_not_observance
    (c : CanonicalJudgmentCase)
    (other : Not (c.judgedInTrial c.judgment c.trial c.baptismalPerson.person c.judgmentAt)) :
    Not (ActualJudgmentByCanon221p2 c) :=
  fun h => other h.2.2.2
#print axioms worker1_c221p2_other_trial_judgment_not_observance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p2_future_judgment_not_observance
    (c : CanonicalJudgmentCase)
    (future : c.baptismalPerson.assessedAt.tick < c.judgmentAt.tick) :
    Not (ActualJudgmentByCanon221p2 c) :=
  fun h => Nat.not_lt_of_ge h.2.2.1 future
#print axioms worker1_c221p2_future_judgment_not_observance


-- CIC:221:p3@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c221p3_right_independent_of_penalty
    (c : CanonicalPenaltyProtectionCase)
    (faithful : ChristianFaithfulByCanon204 c.baptismalPerson)
    (noActual : Not (c.baptismalPerson.facts.facts.eventOccurred c.penaltyEvent c.penaltyAt)) :
    And (PenaltyByCanon221p3 c) (Not (ActualPenaltyRightViolationByCanon221p3 c)) :=
  And.intro faithful (fun h => noActual h.2.2.1)
#print axioms worker1_c221p3_right_independent_of_penalty

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p3_actual_nonconforming_penalty_violates_right
    (c : CanonicalPenaltyProtectionCase)
    (right : PenaltyByCanon221p3 c)
    (actual : ActualCanonicalPenaltyTreatmentByCanon221p3 c)
    (outside : Not (c.penaltyAccordingToApplicableLaw c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt)) :
    And (PenaltyByCanon221p3 c) (ActualPenaltyRightViolationByCanon221p3 c) :=
  And.intro right
    (And.intro (canon221p3_prohibits_canonical_penalty_outside_legal_norm c right actual.1 actual.2.2.1 outside) actual)
#print axioms worker1_c221p3_actual_nonconforming_penalty_violates_right

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p3_proposed_nonconforming_penalty_barred_without_occurrence
    (c : CanonicalPenaltyProtectionCase)
    (right : PenaltyByCanon221p3 c)
    (canonical : c.canonicalPenaltyTreatment c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt)
    (afterBaptism : c.baptismalPerson.baptism.occurredAt.tick <= c.penaltyAt.tick)
    (outside : Not (c.penaltyAccordingToApplicableLaw c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt))
    (noActual : Not (c.baptismalPerson.facts.facts.eventOccurred c.penaltyEvent c.penaltyAt)) :
    And (NonconformingCanonicalPenaltyProhibitedByCanon221p3 c) (Not (ActualPenaltyRightViolationByCanon221p3 c)) :=
  And.intro (canon221p3_prohibits_canonical_penalty_outside_legal_norm c right canonical afterBaptism outside)
    (fun h => noActual h.2.2.1)
#print axioms worker1_c221p3_proposed_nonconforming_penalty_barred_without_occurrence

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p3_law_conforming_penalty_observes_local_constraint
    (c : CanonicalPenaltyProtectionCase)
    (right : PenaltyByCanon221p3 c)
    (actual : ActualCanonicalPenaltyTreatmentByCanon221p3 c)
    (law : c.penaltyAccordingToApplicableLaw c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt) :
    And (PenaltyConstraintObservedByCanon221p3 c) (Not (ActualPenaltyRightViolationByCanon221p3 c)) :=
  And.intro (And.intro right (And.intro actual law)) (fun h => h.1.2.2.2 law)
#print axioms worker1_c221p3_law_conforming_penalty_observes_local_constraint

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p3_noncanonical_treatment_no_this_specific_prohibition
    (c : CanonicalPenaltyProtectionCase)
    (notCanonical : Not (c.canonicalPenaltyTreatment c.penaltyEvent c.baptismalPerson.person c.penalty c.penaltyAt)) :
    Not (NonconformingCanonicalPenaltyProhibitedByCanon221p3 c) :=
  fun h => notCanonical h.2.1
#print axioms worker1_c221p3_noncanonical_treatment_no_this_specific_prohibition

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p3_prebaptismal_act_outside_faithful_right_route
    (c : CanonicalPenaltyProtectionCase)
    (prior : c.penaltyAt.tick < c.baptismalPerson.baptism.occurredAt.tick) :
    Not (NonconformingCanonicalPenaltyProhibitedByCanon221p3 c) :=
  fun h => Nat.not_lt_of_ge h.2.2.1 prior
#print axioms worker1_c221p3_prebaptismal_act_outside_faithful_right_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c221p3_future_penalty_no_actual_violation
    (c : CanonicalPenaltyProtectionCase)
    (future : c.baptismalPerson.assessedAt.tick < c.penaltyAt.tick) :
    Not (ActualPenaltyRightViolationByCanon221p3 c) :=
  fun h => Nat.not_lt_of_ge h.2.2.2.2 future
#print axioms worker1_c221p3_future_penalty_no_actual_violation


-- CIC:222:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c222p1_general_duty_without_actual_assistance
    (c : ChurchSupportCase)
    (faithful : ChristianFaithfulByCanon204 c.baptismalPerson)
    (absent : Not (c.baptismalPerson.facts.facts.eventOccurred c.supportEvent c.supportAt)) :
    And (ChurchSupportByCanon222p1 c) (Not (ActualChurchNeedAssistanceByCanon222p1 c)) :=
  And.intro faithful (fun h => absent h.2.1)
#print axioms worker1_c222p1_general_duty_without_actual_assistance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p1_four_distinct_purposes_within_duty
    (c : ChurchSupportCase)
    (faithful : ChurchSupportByCanon222p1 c)
    (worship : c.churchNeedsForPurpose c.baptismalPerson.church c.need .divineWorship c.supportAt)
    (apostolate : c.churchNeedsForPurpose c.baptismalPerson.church c.need .apostolate c.supportAt)
    (charity : c.churchNeedsForPurpose c.baptismalPerson.church c.need .charity c.supportAt)
    (ministers : c.churchNeedsForPurpose c.baptismalPerson.church c.need .decentSupportOfMinisters c.supportAt) :
    And (ChurchNeedWithinSupportDutyByCanon222p1 { c with purpose := .divineWorship })
      (And (ChurchNeedWithinSupportDutyByCanon222p1 { c with purpose := .apostolate })
        (And (ChurchNeedWithinSupportDutyByCanon222p1 { c with purpose := .charity })
          (ChurchNeedWithinSupportDutyByCanon222p1 { c with purpose := .decentSupportOfMinisters }))) :=
  And.intro (And.intro faithful worship)
    (And.intro (And.intro faithful apostolate) (And.intro (And.intro faithful charity) (And.intro faithful ministers)))
#print axioms worker1_c222p1_four_distinct_purposes_within_duty

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p1_specific_assistance_matches_need
    (c : ChurchSupportCase)
    (faithful : ChurchSupportByCanon222p1 c)
    (need : ChurchNeedByCanon222p1 c)
    (occurred : c.baptismalPerson.facts.facts.eventOccurred c.supportEvent c.supportAt)
    (baptized : c.baptismalPerson.baptism.occurredAt.tick <= c.supportAt.tick)
    (timely : c.supportAt.tick <= c.baptismalPerson.assessedAt.tick)
    (assists : c.assistsNeed c.supportEvent c.baptismalPerson.person c.baptismalPerson.church c.need c.purpose c.supportAt) :
    ActualChurchNeedAssistanceByCanon222p1 c :=
  And.intro (canon222p1_identified_purpose_within_support_duty c faithful need)
    (And.intro occurred (And.intro baptized (And.intro timely assists)))
#print axioms worker1_c222p1_specific_assistance_matches_need

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p1_unestablished_specific_need_preserves_general_duty
    (c : ChurchSupportCase)
    (faithful : ChurchSupportByCanon222p1 c)
    (noNeed : Not (ChurchNeedByCanon222p1 c)) :
    And (ChurchSupportByCanon222p1 c) (Not (ChurchNeedWithinSupportDutyByCanon222p1 c)) :=
  And.intro faithful (fun h => noNeed h.2)
#print axioms worker1_c222p1_unestablished_specific_need_preserves_general_duty

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p1_future_assistance_not_actual_at_assessment
    (c : ChurchSupportCase) (future : c.baptismalPerson.assessedAt.tick < c.supportAt.tick) :
    Not (ActualChurchNeedAssistanceByCanon222p1 c) :=
  fun h => Nat.not_lt_of_ge h.2.2.2.1 future
#print axioms worker1_c222p1_future_assistance_not_actual_at_assessment

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p1_no_matching_assistance_no_actual_contribution_for_need
    (c : ChurchSupportCase)
    (otherNeed : Not (c.assistsNeed c.supportEvent c.baptismalPerson.person c.baptismalPerson.church c.need c.purpose c.supportAt)) :
    Not (ActualChurchNeedAssistanceByCanon222p1 c) :=
  fun h => otherNeed h.2.2.2.2
#print axioms worker1_c222p1_no_matching_assistance_no_actual_contribution_for_need


-- CIC:222:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c222p2_general_duties_without_income_route_or_actual_promotion
    (c : SocialJusticeAndPoorAssistanceCase)
    (faithful : ChristianFaithfulByCanon204 c.baptismalPerson)
    (noMeans : Not (OwnIncomeAssistanceMeansByCanon222p2 c))
    (noJustice : Not (c.baptismalPerson.facts.facts.eventOccurred c.justiceEvent c.justiceAt)) :
    And (And (SocialJusticeByCanon222p2 c) (PoorAssistanceDutyByCanon222p2 c))
      (And (Not (ActualSocialJusticePromotionByCanon222p2 c)) (Not (ActualPoorAssistanceFromOwnIncomeByCanon222p2 c))) :=
  And.intro (canon222p2_faithful_owes_social_justice_and_poor_assistance c faithful)
    (And.intro (fun h => noJustice h.2.1) (fun h => noMeans h.2.1))
#print axioms worker1_c222p2_general_duties_without_income_route_or_actual_promotion

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p2_actual_promotion_independent_of_poor_assistance
    (c : SocialJusticeAndPoorAssistanceCase)
    (duty : SocialJusticeByCanon222p2 c)
    (occurred : c.baptismalPerson.facts.facts.eventOccurred c.justiceEvent c.justiceAt)
    (afterBaptism : c.baptismalPerson.baptism.occurredAt.tick <= c.justiceAt.tick)
    (timely : c.justiceAt.tick <= c.baptismalPerson.assessedAt.tick)
    (promotes : c.promotesSocialJustice c.justiceEvent c.baptismalPerson.person c.justiceAt)
    (otherAidAbsent : Not (c.assistsFromIncome c.assistanceEvent c.baptismalPerson.person c.beneficiaries c.incomeResource c.assistanceAt)) :
    And (ActualSocialJusticePromotionByCanon222p2 c)
      (Not (ActualPoorAssistanceFromOwnIncomeByCanon222p2 c)) :=
  And.intro (And.intro duty (And.intro occurred (And.intro afterBaptism (And.intro timely promotes))))
    (fun h => otherAidAbsent h.2.2.2.2.2.2)
#print axioms worker1_c222p2_actual_promotion_independent_of_poor_assistance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p2_actual_poor_assistance_from_identified_owned_income
    (c : SocialJusticeAndPoorAssistanceCase)
    (duty : PoorAssistanceDutyByCanon222p2 c)
    (income : OwnIncomeAssistanceMeansByCanon222p2 c)
    (poor : c.poorBeneficiaries c.beneficiaries c.assistanceAt)
    (occurred : c.baptismalPerson.facts.facts.eventOccurred c.assistanceEvent c.assistanceAt)
    (afterBaptism : c.baptismalPerson.baptism.occurredAt.tick <= c.assistanceAt.tick)
    (timely : c.assistanceAt.tick <= c.baptismalPerson.assessedAt.tick)
    (aid : c.assistsFromIncome c.assistanceEvent c.baptismalPerson.person c.beneficiaries c.incomeResource c.assistanceAt) :
    ActualPoorAssistanceFromOwnIncomeByCanon222p2 c :=
  And.intro duty (And.intro income (And.intro poor (And.intro occurred (And.intro afterBaptism (And.intro timely aid)))))
#print axioms worker1_c222p2_actual_poor_assistance_from_identified_owned_income

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p2_no_owned_income_at_event_blocks_this_means
    (c : SocialJusticeAndPoorAssistanceCase)
    (duty : PoorAssistanceDutyByCanon222p2 c)
    (noIncome : Not (c.ownIncomeBeforeContribution c.baptismalPerson.person c.incomeResource c.assistanceEvent c.assistanceAt)) :
    And (PoorAssistanceDutyByCanon222p2 c) (Not (ActualPoorAssistanceFromOwnIncomeByCanon222p2 c)) :=
  And.intro duty (fun h => noIncome h.2.1)
#print axioms worker1_c222p2_no_owned_income_at_event_blocks_this_means

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p2_no_poor_beneficiaries_blocks_this_actual_assistance_route
    (c : SocialJusticeAndPoorAssistanceCase)
    (notPoor : Not (c.poorBeneficiaries c.beneficiaries c.assistanceAt)) :
    Not (ActualPoorAssistanceFromOwnIncomeByCanon222p2 c) :=
  fun h => notPoor h.2.2.1
#print axioms worker1_c222p2_no_poor_beneficiaries_blocks_this_actual_assistance_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c222p2_future_contribution_not_actual_assistance
    (c : SocialJusticeAndPoorAssistanceCase)
    (future : c.baptismalPerson.assessedAt.tick < c.assistanceAt.tick) :
    Not (ActualPoorAssistanceFromOwnIncomeByCanon222p2 c) :=
  fun h => Nat.not_lt_of_ge h.2.2.2.2.2.1 future
#print axioms worker1_c222p2_future_contribution_not_actual_assistance


-- CIC:223:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c223p1_individual_exercise_subject_to_duty_before_performance
    (c : ResponsibleRightsExerciseCase)
    (faithful : ChristianFaithfulByCanon204 c.baptismalPerson)
    (individual : c.mode = .individually)
    (own : c.exerciseOfOwnRight c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt)
    (baptized : c.baptismalPerson.baptism.occurredAt.tick <= c.exerciseAt.tick)
    (absent : Not (c.baptismalPerson.facts.facts.eventOccurred c.exercise c.exerciseAt)) :
    And (ResponsibleRightsExerciseByCanon223p1 c) (Not (ActualRightsExerciseByCanon223p1 c)) := by
  have mode : RightsExerciseModeSupportedByCanon223p1 c := by
    simp [RightsExerciseModeSupportedByCanon223p1, individual]
  exact And.intro (And.intro faithful (And.intro mode (And.intro own baptized))) (fun h => absent h.2.1)
#print axioms worker1_c223p1_individual_exercise_subject_to_duty_before_performance

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c223p1_joined_association_exercise_subject_to_duty
    (c : ResponsibleRightsExerciseCase)
    (association : CanonLaw.Ontology.InstitutionId)
    (faithful : ChristianFaithfulByCanon204 c.baptismalPerson)
    (joint : c.mode = .inAssociation association)
    (joined : c.joinedInAssociationAt c.baptismalPerson.person association c.exerciseAt)
    (own : c.exerciseOfOwnRight c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt)
    (baptized : c.baptismalPerson.baptism.occurredAt.tick <= c.exerciseAt.tick) :
    ResponsibleRightsExerciseByCanon223p1 c := by
  have mode : RightsExerciseModeSupportedByCanon223p1 c := by
    simpa [RightsExerciseModeSupportedByCanon223p1, joint] using joined
  exact And.intro faithful (And.intro mode (And.intro own baptized))
#print axioms worker1_c223p1_joined_association_exercise_subject_to_duty

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p1_association_mode_needs_actual_joining
    (c : ResponsibleRightsExerciseCase)
    (association : CanonLaw.Ontology.InstitutionId)
    (joint : c.mode = .inAssociation association)
    (notJoined : Not (c.joinedInAssociationAt c.baptismalPerson.person association c.exerciseAt)) :
    Not (ResponsibleRightsExerciseByCanon223p1 c) := by
  intro h
  apply notJoined
  simpa [RightsExerciseModeSupportedByCanon223p1, joint] using h.2.1
#print axioms worker1_c223p1_association_mode_needs_actual_joining

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p1_observance_all_three_considerations
    (c : ResponsibleRightsExerciseCase)
    (actual : ActualRightsExerciseByCanon223p1 c)
    (good : c.takesAccountOfChurchCommonGood c.exercise c.baptismalPerson.person c.right c.mode c.baptismalPerson.church c.exerciseAt)
    (rights : c.takesAccountOfOthersRights c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt)
    (duties : c.takesAccountOfOwnDutiesToOthers c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt) :
    ResponsibleRightsExerciseObservedByCanon223p1 c :=
  And.intro actual (And.intro good (And.intro rights duties))
#print axioms worker1_c223p1_observance_all_three_considerations

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p1_omitting_own_duties_consideration_not_observed
    (c : ResponsibleRightsExerciseCase)
    (actual : ActualRightsExerciseByCanon223p1 c)
    (_good : c.takesAccountOfChurchCommonGood c.exercise c.baptismalPerson.person c.right c.mode c.baptismalPerson.church c.exerciseAt)
    (_rights : c.takesAccountOfOthersRights c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt)
    (omission : Not (c.takesAccountOfOwnDutiesToOthers c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt)) :
    And (ResponsibleRightsExerciseByCanon223p1 c) (Not (ResponsibleRightsExerciseObservedByCanon223p1 c)) :=
  And.intro actual.1 (fun h => omission h.2.2.2)
#print axioms worker1_c223p1_omitting_own_duties_consideration_not_observed

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p1_unrelated_action_not_own_right_exercise
    (c : ResponsibleRightsExerciseCase)
    (notOwn : Not (c.exerciseOfOwnRight c.exercise c.baptismalPerson.person c.right c.mode c.exerciseAt)) :
    Not (ResponsibleRightsExerciseByCanon223p1 c) :=
  fun h => notOwn h.2.2.1
#print axioms worker1_c223p1_unrelated_action_not_own_right_exercise

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p1_future_exercise_not_actual_observance
    (c : ResponsibleRightsExerciseCase) (future : c.baptismalPerson.assessedAt.tick < c.exerciseAt.tick) :
    Not (ResponsibleRightsExerciseObservedByCanon223p1 c) :=
  fun h => Nat.not_lt_of_ge h.1.2.2 future
#print axioms worker1_c223p1_future_exercise_not_actual_observance


-- CIC:223:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p2_permission_independent_of_actual_regulation
    (c : EcclesiasticalRightsRegulationCase)
    (competence : c.authorityCompetentForExerciseRegulation c.authority c.church c.right c.affectedScope c.regulationAt)
    (proper : c.rightProperToChristianFaithful c.church c.right c.regulationAt)
    (exercise : c.concernsRegulationOfExercise c.regulation c.authority c.church c.right c.affectedScope c.regulationAt)
    (good : c.regulationInViewOfCommonGood c.regulation c.authority c.church c.right c.affectedScope c.regulationAt)
    (absent : Not (c.facts.facts.eventOccurred c.regulation c.regulationAt)) :
    And (EcclesiasticalRegulationByCanon223p2 c) (Not (AuthorizedRegulationPerformedByCanon223p2 c)) :=
  And.intro (authority_regulation_is_conditioned_by_competence_and_common_good c competence proper exercise good)
    (fun h => absent h.2.1)
#print axioms worker1_c223p2_permission_independent_of_actual_regulation

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p2_authorized_actual_same_regulation
    (c : EcclesiasticalRightsRegulationCase)
    (authority : EcclesiasticalRegulationByCanon223p2 c)
    (actual : c.facts.facts.eventOccurred c.regulation c.regulationAt)
    (timely : c.regulationAt.tick <= c.assessedAt.tick)
    (directed : c.actuallyDirectsExercise c.regulation c.authority c.church c.right c.affectedScope c.regulationAt) :
    AuthorizedRegulationPerformedByCanon223p2 c :=
  And.intro authority (And.intro actual (And.intro timely directed))
#print axioms worker1_c223p2_authorized_actual_same_regulation

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p2_actual_regulation_without_competence_not_authorized
    (c : EcclesiasticalRightsRegulationCase)
    (actual : ActualEcclesiasticalRegulationByCanon223p2 c)
    (noCompetence : Not (c.authorityCompetentForExerciseRegulation c.authority c.church c.right c.affectedScope c.regulationAt)) :
    And (ActualEcclesiasticalRegulationByCanon223p2 c) (Not (AuthorizedRegulationPerformedByCanon223p2 c)) :=
  And.intro actual (fun h => noCompetence h.1.1)
#print axioms worker1_c223p2_actual_regulation_without_competence_not_authorized

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p2_no_common_good_aim_no_authorization_route
    (c : EcclesiasticalRightsRegulationCase)
    (noGood : Not (c.regulationInViewOfCommonGood c.regulation c.authority c.church c.right c.affectedScope c.regulationAt)) :
    Not (EcclesiasticalRegulationByCanon223p2 c) :=
  fun h => noGood h.2.2.2
#print axioms worker1_c223p2_no_common_good_aim_no_authorization_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p2_nonproper_right_or_nonexercise_measure_outside_route
    (c : EcclesiasticalRightsRegulationCase)
    (outside : Or (Not (c.rightProperToChristianFaithful c.church c.right c.regulationAt))
      (Not (c.concernsRegulationOfExercise c.regulation c.authority c.church c.right c.affectedScope c.regulationAt))) :
    Not (EcclesiasticalRegulationByCanon223p2 c) := by
  intro h
  rcases outside with noProper | noExercise
  exact noProper h.2.1
  exact noExercise h.2.2.1
#print axioms worker1_c223p2_nonproper_right_or_nonexercise_measure_outside_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c223p2_future_regulation_not_actual_performance
    (c : EcclesiasticalRightsRegulationCase)
    (future : c.assessedAt.tick < c.regulationAt.tick) :
    Not (ActualEcclesiasticalRegulationByCanon223p2 c) :=
  fun h => Nat.not_lt_of_ge h.2.1 future
#print axioms worker1_c223p2_future_regulation_not_actual_performance


-- CIC:224:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c224_common_right_retained
    (c : LayTitleScope)
    (_right : c.entitlementKind = .right)
    (lay : LayTitleScopeByCanon224 c)
    (common : CommonFaithfulEntitlementSourceByCanon224 c)
    (conditions : c.particularEntitlementConditionsMet c.canonNumber c.provision c.entitlementKind c.entitlement
      c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) :
    CumulativeLayEntitlementByCanon224 c :=
  lay_title_adds_to_common_faithful_rights c lay conditions (Or.inl common)
#print axioms worker1_c224_common_right_retained

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c224_other_canon_duty_retained
    (c : LayTitleScope)
    (_duty : c.entitlementKind = .duty)
    (lay : LayTitleScopeByCanon224 c)
    (other : OtherCanonEntitlementSourceByCanon224 c)
    (conditions : c.particularEntitlementConditionsMet c.canonNumber c.provision c.entitlementKind c.entitlement
      c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) :
    CumulativeLayEntitlementByCanon224 c :=
  lay_title_adds_to_common_faithful_rights c lay conditions (Or.inr (Or.inl other))
#print axioms worker1_c224_other_canon_duty_retained

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c224_title_entitlement_at_last_canon_boundary
    (c : LayTitleScope)
    (lay : LayTitleScopeByCanon224 c)
    (last : c.canonNumber = 231)
    (enumerated : c.enumeratedInLayTitle c.canonNumber c.provision c.entitlementKind c.entitlement)
    (conditions : c.particularEntitlementConditionsMet c.canonNumber c.provision c.entitlementKind c.entitlement
      c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) :
    CumulativeLayEntitlementByCanon224 c := by
  have lower : 224 <= c.canonNumber := by simpa [last] using (show 224 <= 231 from by decide)
  have upper : c.canonNumber <= 231 := by simpa [last] using Nat.le_refl 231
  exact lay_title_adds_to_common_faithful_rights c lay conditions
    (Or.inr (Or.inr (And.intro lower (And.intro upper enumerated))))
#print axioms worker1_c224_title_entitlement_at_last_canon_boundary

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c224_outside_title_range_cannot_enter_via_title_source
    (c : LayTitleScope) (after : 231 < c.canonNumber) :
    Not (LayTitleEntitlementSourceByCanon224 c) :=
  fun h => Nat.not_lt_of_ge h.2.1 after
#print axioms worker1_c224_outside_title_range_cannot_enter_via_title_source

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c224_general_scope_persists_despite_missing_particular_conditions
    (c : LayTitleScope)
    (lay : LayTitleScopeByCanon224 c)
    (noConditions : Not (c.particularEntitlementConditionsMet c.canonNumber c.provision c.entitlementKind c.entitlement
      c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt)) :
    And (LayTitleScopeByCanon224 c) (Not (CumulativeLayEntitlementByCanon224 c)) :=
  And.intro lay (fun h => noConditions h.2.1)
#print axioms worker1_c224_general_scope_persists_despite_missing_particular_conditions

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c224_clerical_subject_no_lay_specific_route
    (c : LayTitleScope)
    (cleric : ClericalClassificationByCanon207p1 c.role) :
    And (Not (LayTitleScopeByCanon224 c)) (Not (CumulativeLayEntitlementByCanon224 c)) :=
  And.intro (clerical_and_lay_classifications_exclusive c.role cleric)
    (fun h => clerical_and_lay_classifications_exclusive c.role cleric h.1)
#print axioms worker1_c224_clerical_subject_no_lay_specific_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c224_unreviewed_ministerial_status_no_lay_classification
    (c : LayTitleScope) (unreviewed : Not c.role.ministerialStatusReviewComplete) :
    Not (LayTitleScopeByCanon224 c) :=
  fun h => unreviewed h.2.1
#print axioms worker1_c224_unreviewed_ministerial_status_no_lay_classification


-- CIC:225:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p1_general_right_duty_without_confirmation_or_work
    (c : LayApostolateCase)
    (lay : LayApostolateByCanon225p1 c)
    (notConfirmed : Not (RecognizedConfirmationForLayApostolateByCanon225p1 c))
    (noWork : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.apostolicEvent c.apostolicAt)) :
    And (And (LayApostolateRightByCanon225p1 c) (LayApostolateDutyByCanon225p1 c))
      (And (Not (LayApostolateSacramentalBasisByCanon225p1 c)) (Not (ActualLayApostolicWorkByCanon225p1 c))) :=
  And.intro (lay_apostolate_general_right_and_duty_by_canon225p1 c lay)
    (And.intro (fun h => notConfirmed h.2) (fun h => noWork h.2.2.1))
#print axioms worker1_c225p1_general_right_duty_without_confirmation_or_work

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p1_same_person_recognized_confirmation_retains_sacramental_basis
    (c : LayApostolateCase)
    (lay : LayApostolateByCanon225p1 c)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.confirmation.id c.confirmation.occurredAt)
    (afterBaptism : c.role.baptismalPerson.baptism.occurredAt.tick <= c.confirmation.occurredAt.tick)
    (timely : c.confirmation.occurredAt.tick <= c.role.baptismalPerson.assessedAt.tick)
    (recognized : c.recognizedConfirmation c.confirmation.id c.role.baptismalPerson.person c.confirmation.occurredAt) :
    LayApostolateSacramentalBasisByCanon225p1 c :=
  And.intro lay (And.intro occurred (And.intro afterBaptism (And.intro timely recognized)))
#print axioms worker1_c225p1_same_person_recognized_confirmation_retains_sacramental_basis

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p1_actual_individual_purpose_directed_work
    (c : LayApostolateCase)
    (lay : LayApostolateByCanon225p1 c)
    (individual : c.mode = .individually)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.apostolicEvent c.apostolicAt)
    (baptized : c.role.baptismalPerson.baptism.occurredAt.tick <= c.apostolicAt.tick)
    (timely : c.apostolicAt.tick <= c.role.baptismalPerson.assessedAt.tick)
    (work : c.worksForUniversalKnowledgeAndAcceptanceOfSalvation c.apostolicEvent c.role.baptismalPerson.person c.mode c.audience c.apostolicAt) :
    ActualLayApostolicWorkByCanon225p1 c := by
  have mode : LayApostolateModeSupportedByCanon225p1 c := by
    simp [LayApostolateModeSupportedByCanon225p1, individual]
  exact And.intro lay (And.intro mode (And.intro occurred (And.intro baptized (And.intro timely work))))
#print axioms worker1_c225p1_actual_individual_purpose_directed_work

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p1_actual_association_purpose_directed_work
    (c : LayApostolateCase)
    (a : CanonLaw.Ontology.InstitutionId)
    (lay : LayApostolateByCanon225p1 c)
    (joint : c.mode = .inAssociation a)
    (joined : c.joinedInAssociationAt c.role.baptismalPerson.person a c.apostolicAt)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.apostolicEvent c.apostolicAt)
    (baptized : c.role.baptismalPerson.baptism.occurredAt.tick <= c.apostolicAt.tick)
    (timely : c.apostolicAt.tick <= c.role.baptismalPerson.assessedAt.tick)
    (work : c.worksForUniversalKnowledgeAndAcceptanceOfSalvation c.apostolicEvent c.role.baptismalPerson.person c.mode c.audience c.apostolicAt) :
    ActualLayApostolicWorkByCanon225p1 c := by
  have mode : LayApostolateModeSupportedByCanon225p1 c := by
    simpa [LayApostolateModeSupportedByCanon225p1, joint] using joined
  exact And.intro lay (And.intro mode (And.intro occurred (And.intro baptized (And.intro timely work))))
#print axioms worker1_c225p1_actual_association_purpose_directed_work

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p1_not_joined_no_association_work_route
    (c : LayApostolateCase)
    (a : CanonLaw.Ontology.InstitutionId)
    (joint : c.mode = .inAssociation a)
    (notJoined : Not (c.joinedInAssociationAt c.role.baptismalPerson.person a c.apostolicAt)) :
    Not (ActualLayApostolicWorkByCanon225p1 c) := by
  intro h
  apply notJoined
  simpa [LayApostolateModeSupportedByCanon225p1, joint] using h.2.1
#print axioms worker1_c225p1_not_joined_no_association_work_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p1_only_through_laity_relevant_audience_heightens_duty
    (c : LayApostolateCase)
    (duty : LayApostolateDutyByCanon225p1 c)
    (relevant : c.audienceWithinLayApostolicCircumstances c.audience c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt)
    (only : c.audienceCanHearGospelAndKnowChristOnlyThroughLaity c.audience c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt) :
    MorePressingLayApostolateDutyByCanon225p1 c :=
  And.intro duty (And.intro relevant only)
#print axioms worker1_c225p1_only_through_laity_relevant_audience_heightens_duty

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p1_no_urgency_evidence_retains_general_duty
    (c : LayApostolateCase)
    (duty : LayApostolateDutyByCanon225p1 c)
    (notOnly : Not (c.audienceCanHearGospelAndKnowChristOnlyThroughLaity c.audience c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt)) :
    And (LayApostolateDutyByCanon225p1 c) (Not (MorePressingLayApostolateDutyByCanon225p1 c)) :=
  And.intro duty (fun h => notOnly h.2.2)
#print axioms worker1_c225p1_no_urgency_evidence_retains_general_duty

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p1_future_confirmation_no_evidenced_sacramental_basis
    (c : LayApostolateCase)
    (future : c.role.baptismalPerson.assessedAt.tick < c.confirmation.occurredAt.tick) :
    Not (LayApostolateSacramentalBasisByCanon225p1 c) :=
  fun h => Nat.not_lt_of_ge h.2.2.2.1 future
#print axioms worker1_c225p1_future_confirmation_no_evidenced_sacramental_basis


-- CIC:225:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p2_general_duty_independent_of_specific_condition_route
    (c : LayTemporalApostolateCase)
    (duty : LayTemporalApostolateByCanon225p2 c)
    (noScope : Not (TemporalActivityWithinOwnConditionByCanon225p2 c)) :
    And (LayTemporalApostolateByCanon225p2 c) (Not (ScopedLayTemporalApostolateDutyByCanon225p2 c)) :=
  And.intro duty (fun h => noScope h.2)
#print axioms worker1_c225p2_general_duty_independent_of_specific_condition_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p2_temporal_affair_without_secular_function_qualifies
    (c : LayTemporalApostolateCase)
    (_kind : c.kind = .temporalAffair)
    (duty : LayTemporalApostolateByCanon225p2 c)
    (status : c.role.baptismalPerson.facts.facts.hasStatus c.role.baptismalPerson.person c.workCondition c.workAt)
    (within : c.activityWithinOwnCondition c.role.baptismalPerson.person c.workCondition c.work c.activity c.kind c.workAt) :
    ScopedLayTemporalApostolateDutyByCanon225p2 c :=
  And.intro duty (And.intro status within)
#print axioms worker1_c225p2_temporal_affair_without_secular_function_qualifies

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p2_secular_function_qualifies
    (c : LayTemporalApostolateCase)
    (_kind : c.kind = .secularFunction)
    (duty : LayTemporalApostolateByCanon225p2 c)
    (within : TemporalActivityWithinOwnConditionByCanon225p2 c) :
    ScopedLayTemporalApostolateDutyByCanon225p2 c :=
  And.intro duty within
#print axioms worker1_c225p2_secular_function_qualifies

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p2_scoped_duty_without_actual_activity
    (c : LayTemporalApostolateCase)
    (duty : ScopedLayTemporalApostolateDutyByCanon225p2 c)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.work c.workAt)) :
    And (ScopedLayTemporalApostolateDutyByCanon225p2 c) (Not (ActualLayTemporalApostolateByCanon225p2 c)) :=
  And.intro duty (fun h => absent h.1.2.1)
#print axioms worker1_c225p2_scoped_duty_without_actual_activity

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p2_actual_activity_contributes_and_witnesses
    (c : LayTemporalApostolateCase)
    (actual : ActualLayTemporalActivityByCanon225p2 c)
    (imbues : c.contributesToImbuingWithGospel c.work c.role.baptismalPerson.person c.activity c.kind c.workAt)
    (perfects : c.contributesToPerfectingWithGospel c.work c.role.baptismalPerson.person c.activity c.kind c.workAt)
    (witness : c.witnessesChristThroughActivity c.work c.role.baptismalPerson.person c.activity c.kind c.workAt) :
    ActualLayTemporalApostolateByCanon225p2 c :=
  And.intro actual (And.intro imbues (And.intro perfects witness))
#print axioms worker1_c225p2_actual_activity_contributes_and_witnesses

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p2_missing_perfection_contribution_not_full_observance
    (c : LayTemporalApostolateCase)
    (actual : ActualLayTemporalActivityByCanon225p2 c)
    (_imbues : c.contributesToImbuingWithGospel c.work c.role.baptismalPerson.person c.activity c.kind c.workAt)
    (_witness : c.witnessesChristThroughActivity c.work c.role.baptismalPerson.person c.activity c.kind c.workAt)
    (noPerfecting : Not (c.contributesToPerfectingWithGospel c.work c.role.baptismalPerson.person c.activity c.kind c.workAt)) :
    And (ActualLayTemporalActivityByCanon225p2 c) (Not (ActualLayTemporalApostolateByCanon225p2 c)) :=
  And.intro actual (fun h => noPerfecting h.2.2.1)
#print axioms worker1_c225p2_missing_perfection_contribution_not_full_observance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c225p2_future_work_not_actual_apostolate
    (c : LayTemporalApostolateCase)
    (future : c.role.baptismalPerson.assessedAt.tick < c.workAt.tick) :
    Not (ActualLayTemporalApostolateByCanon225p2 c) :=
  fun h => Nat.not_lt_of_ge h.1.2.2.2.1 future
#print axioms worker1_c225p2_future_work_not_actual_apostolate


-- CIC:226:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c226p1_same_married_lay_subject_both_readings
    (c : MaritalVocationCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (married : c.livesInMaritalState c.role.baptismalPerson.person c.marriage c.role.baptismalPerson.assessedAt) :
    And (FamilyVocationByCanon226p1 { c with subjectReading := .layTitleContext })
      (FamilyVocationByCanon226p1 { c with subjectReading := .marriedFaithfulText }) :=
  And.intro (And.intro lay married) (And.intro lay.1 married)
#print axioms worker1_c226p1_same_married_lay_subject_both_readings

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c226p1_same_married_cleric_distinguishes_readings
    (c : MaritalVocationCase)
    (cleric : ClericalClassificationByCanon207p1 c.role)
    (married : c.livesInMaritalState c.role.baptismalPerson.person c.marriage c.role.baptismalPerson.assessedAt) :
    And (FamilyVocationByCanon226p1 { c with subjectReading := .marriedFaithfulText })
      (Not (FamilyVocationByCanon226p1 { c with subjectReading := .layTitleContext })) :=
  And.intro (And.intro cleric.1 married)
    (fun h => clerical_and_lay_classifications_exclusive c.role cleric h.1)
#print axioms worker1_c226p1_same_married_cleric_distinguishes_readings

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c226p1_no_marital_state_no_specific_duty
    (c : MaritalVocationCase)
    (notMarried : Not (c.livesInMaritalState c.role.baptismalPerson.person c.marriage c.role.baptismalPerson.assessedAt)) :
    And (Not (FamilyVocationByCanon226p1 { c with subjectReading := .layTitleContext }))
      (Not (FamilyVocationByCanon226p1 { c with subjectReading := .marriedFaithfulText })) :=
  And.intro (fun h => notMarried h.2) (fun h => notMarried h.2)
#print axioms worker1_c226p1_no_marital_state_no_specific_duty

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c226p1_duty_independent_of_actual_work
    (c : MaritalVocationCase)
    (subject : MaritalVocationSubjectByCanon226p1 c)
    (maritalState : c.livesInMaritalState c.role.baptismalPerson.person c.marriage c.role.baptismalPerson.assessedAt)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.work c.workAt)) :
    And (FamilyVocationByCanon226p1 c) (Not (ActualMaritalVocationWorkByCanon226p1 c)) :=
  And.intro (marital_vocation_duty_for_subject_living_in_marital_state c subject maritalState)
    (fun h => absent h.2.1)
#print axioms worker1_c226p1_duty_independent_of_actual_work

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c226p1_actual_work_own_vocation_same_marriage_family
    (c : MaritalVocationCase)
    (duty : FamilyVocationByCanon226p1 c)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.work c.workAt)
    (baptized : c.role.baptismalPerson.baptism.occurredAt.tick <= c.workAt.tick)
    (timely : c.workAt.tick <= c.role.baptismalPerson.assessedAt.tick)
    (maritalAtWork : c.livesInMaritalState c.role.baptismalPerson.person c.marriage c.workAt)
    (vocation : c.workAccordingToOwnVocation c.work c.role.baptismalPerson.person c.marriage c.family c.workAt)
    (family : c.workThroughMarriageAndFamily c.work c.role.baptismalPerson.person c.marriage c.family c.workAt)
    (purpose : c.worksTowardBuildingUpPeopleOfGod c.work c.role.baptismalPerson.person c.role.baptismalPerson.church c.marriage c.family c.workAt) :
    ActualMaritalVocationWorkByCanon226p1 c :=
  And.intro duty (And.intro occurred (And.intro baptized (And.intro timely
    (And.intro maritalAtWork (And.intro vocation (And.intro family purpose))))))
#print axioms worker1_c226p1_actual_work_own_vocation_same_marriage_family

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c226p1_unrelated_family_work_cannot_show_observed_duty
    (c : MaritalVocationCase)
    (duty : FamilyVocationByCanon226p1 c)
    (noFamily : Not (c.workThroughMarriageAndFamily c.work c.role.baptismalPerson.person c.marriage c.family c.workAt)) :
    And (FamilyVocationByCanon226p1 c) (Not (ActualMaritalVocationWorkByCanon226p1 c)) :=
  And.intro duty (fun h => noFamily h.2.2.2.2.2.2.1)
#print axioms worker1_c226p1_unrelated_family_work_cannot_show_observed_duty

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c226p1_future_work_not_actual
    (c : MaritalVocationCase) (future : c.role.baptismalPerson.assessedAt.tick < c.workAt.tick) :
    Not (ActualMaritalVocationWorkByCanon226p1 c) :=
  fun h => Nat.not_lt_of_ge h.2.2.2.1 future
#print axioms worker1_c226p1_future_work_not_actual


-- CIC:226:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c226p2_general_parent_right_duty_without_christian_context
    (c : ParentalEducationCase)
    (church : CanonLaw.Ontology.InstitutionId)
    (broad : c.subjectReading = .parentalText)
    (parent : ParentRelationshipAtByCanon226p2 c c.assessedAt)
    (noRole : c.roleAt c.assessedAt = none) :
    And (And (ParentalEducationRightByCanon226p2 c) (GravestParentalEducationDutyByCanon226p2 c))
      (Not (PrimaryChristianEducationDutyByCanon226p2 c church)) := by
  have scope : ParentalSubjectAtByCanon226p2 c c.assessedAt := by
    simp [ParentalSubjectAtByCanon226p2, broad]
  exact And.intro (parents_hold_both_education_right_and_duty c (And.intro parent scope))
    (fun h => by
      rcases h.2 with ⟨role, proof⟩
      rw [noRole] at proof
      cases proof.1)
#print axioms worker1_c226p2_general_parent_right_duty_without_christian_context

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c226p2_same_lay_christian_parent_both_direct_readings
    (c : ParentalEducationCase) (role : EcclesialRoleCase)
    (church : CanonLaw.Ontology.InstitutionId)
    (parent : ParentRelationshipAtByCanon226p2 c c.assessedAt)
    (linked : c.roleAt c.assessedAt = some role)
    (sameParent : role.baptismalPerson.person = c.parent)
    (sameTime : role.baptismalPerson.assessedAt = c.assessedAt)
    (sameChurch : role.baptismalPerson.church = church)
    (lay : LayClassificationByCanon207p1 role) :
    And (PrimaryChristianEducationDutyByCanon226p2 {c with subjectReading := .layTitleContext} church)
      (PrimaryChristianEducationDutyByCanon226p2 {c with subjectReading := .parentalText} church) := by
  exact And.intro
    (And.intro (And.intro parent (Exists.intro role (And.intro linked (And.intro sameParent (And.intro sameTime lay)))))
      (Exists.intro role (And.intro linked (And.intro sameParent (And.intro sameTime (And.intro sameChurch lay.1))))))
    (And.intro (And.intro parent True.intro)
      (Exists.intro role (And.intro linked (And.intro sameParent (And.intro sameTime (And.intro sameChurch lay.1))))))
#print axioms worker1_c226p2_same_lay_christian_parent_both_direct_readings

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c226p2_same_clerical_christian_parent_distinguishes_readings
    (c : ParentalEducationCase) (role : EcclesialRoleCase)
    (church : CanonLaw.Ontology.InstitutionId)
    (parent : ParentRelationshipAtByCanon226p2 c c.assessedAt)
    (linked : c.roleAt c.assessedAt = some role)
    (sameParent : role.baptismalPerson.person = c.parent)
    (sameTime : role.baptismalPerson.assessedAt = c.assessedAt)
    (sameChurch : role.baptismalPerson.church = church)
    (cleric : ClericalClassificationByCanon207p1 role) :
    And (PrimaryChristianEducationDutyByCanon226p2 {c with subjectReading := .parentalText} church)
      (Not (ParentalEducationByCanon226p2 {c with subjectReading := .layTitleContext})) := by
  constructor
  exact And.intro (And.intro parent True.intro)
      (Exists.intro role (And.intro linked (And.intro sameParent (And.intro sameTime (And.intro sameChurch cleric.1)))))
  intro h
  rcases h.2 with ⟨other, evidence⟩
  have otherLinked : c.roleAt c.assessedAt = some other := evidence.1
  have same : other = role := Option.some.inj (otherLinked.symm.trans linked)
  subst other
  exact clerical_and_lay_classifications_exclusive role cleric evidence.2.2.2
#print axioms worker1_c226p2_same_clerical_christian_parent_distinguishes_readings

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.Adoption in
theorem worker1_c226p2_same_lawfully_adopted_child_establishes_parent_route
    (c : ParentalEducationCase) (adoption : AdoptionCase)
    (broad : c.subjectReading = .parentalText)
    (chosen : c.adoption = some adoption)
    (child : adoption.child = c.child)
    (timely : adoption.occurrence.occurredAt.tick <= c.assessedAt.tick)
    (recognized : ConsideredChildOfByCanon110 adoption c.parent) :
    ParentalEducationByCanon226p2 c := by
  have scope : ParentalSubjectAtByCanon226p2 c c.assessedAt := by
    simp [ParentalSubjectAtByCanon226p2, broad]
  exact And.intro (Or.inr (Exists.intro adoption (And.intro chosen (And.intro child (And.intro timely recognized))))) scope
#print axioms worker1_c226p2_same_lawfully_adopted_child_establishes_parent_route

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.Adoption in
theorem worker1_c226p2_other_adopted_child_cannot_establish_relation
    (c : ParentalEducationCase) (adoption : AdoptionCase)
    (chosen : c.adoption = some adoption)
    (notSameChild : Not (adoption.child = c.child))
    (noBiology : Not (c.gaveLifeToChildBy c.parent c.child c.assessedAt)) :
    Not (ParentRelationshipAtByCanon226p2 c c.assessedAt) := by
  intro h
  rcases h with birth | adopted
  exact noBiology birth
  rcases adopted with ⟨other, evidence⟩
  have same : other = adoption := Option.some.inj (evidence.1.symm.trans chosen)
  subst other
  exact notSameChild evidence.2.1
#print axioms worker1_c226p2_other_adopted_child_cannot_establish_relation

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.Adoption in
theorem worker1_c226p2_future_adoption_cannot_establish_current_parent_relation
    (c : ParentalEducationCase) (adoption : AdoptionCase)
    (chosen : c.adoption = some adoption)
    (future : c.assessedAt.tick < adoption.occurrence.occurredAt.tick)
    (noBiology : Not (c.gaveLifeToChildBy c.parent c.child c.assessedAt)) :
    Not (ParentRelationshipAtByCanon226p2 c c.assessedAt) := by
  intro h
  rcases h with birth | adopted
  exact noBiology birth
  rcases adopted with ⟨other, evidence⟩
  have same : other = adoption := Option.some.inj (evidence.1.symm.trans chosen)
  subst other
  exact Nat.not_lt_of_ge evidence.2.2.1 future
#print axioms worker1_c226p2_future_adoption_cannot_establish_current_parent_relation

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c226p2_right_duties_persist_without_actual_education_or_care
    (c : ParentalEducationCase)
    (church : CanonLaw.Ontology.InstitutionId)
    (primary : PrimaryChristianEducationDutyByCanon226p2 c church)
    (absent : Not (c.facts.facts.eventOccurred c.educationEvent c.educationAt)) :
    And (And (ParentalEducationRightByCanon226p2 c) (GravestParentalEducationDutyByCanon226p2 c))
      (And (Not (ActualParentalEducationByCanon226p2 c)) (Not (ActualChristianEducationCareByCanon226p2 c church))) :=
  And.intro (parents_hold_both_education_right_and_duty c primary.1)
    (And.intro (fun h => absent h.2.1) (fun h => absent h.2.1))
#print axioms worker1_c226p2_right_duties_persist_without_actual_education_or_care

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c226p2_actual_care_according_to_doctrine_same_child_and_event
    (c : ParentalEducationCase)
    (church : CanonLaw.Ontology.InstitutionId)
    (duty : PrimaryChristianEducationDutyAtByCanon226p2 c c.educationAt church)
    (occurred : c.facts.facts.eventOccurred c.educationEvent c.educationAt)
    (timely : c.educationAt.tick <= c.assessedAt.tick)
    (care : c.caresForChristianEducationAccordingToChurchDoctrine c.educationEvent c.parent c.child church c.educationAt) :
    ActualChristianEducationCareByCanon226p2 c church :=
  And.intro duty (And.intro occurred (And.intro timely care))
#print axioms worker1_c226p2_actual_care_according_to_doctrine_same_child_and_event

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c226p2_actual_general_education_not_necessarily_christian_care
    (c : ParentalEducationCase)
    (church : CanonLaw.Ontology.InstitutionId)
    (parent : ParentalEducationAtByCanon226p2 c c.educationAt)
    (occurred : c.facts.facts.eventOccurred c.educationEvent c.educationAt)
    (timely : c.educationAt.tick <= c.assessedAt.tick)
    (educates : c.educatesChild c.educationEvent c.parent c.child c.educationAt)
    (noCare : Not (c.caresForChristianEducationAccordingToChurchDoctrine c.educationEvent c.parent c.child church c.educationAt)) :
    And (ActualParentalEducationByCanon226p2 c) (Not (ActualChristianEducationCareByCanon226p2 c church)) :=
  And.intro (And.intro parent (And.intro occurred (And.intro timely educates))) (fun h => noCare h.2.2.2)
#print axioms worker1_c226p2_actual_general_education_not_necessarily_christian_care


-- CIC:227:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c227_freedom_right_without_recognition_or_use
    (c : CivilFreedomCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (common : c.freedomCommonToCitizensInCivilAffairs c.civilPolity c.freedom c.civilAffair c.role.baptismalPerson.assessedAt)
    (notRecognized : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.recognition c.role.baptismalPerson.assessedAt))
    (notUsed : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.exercise c.role.baptismalPerson.assessedAt)) :
    And (CivilFreedomByCanon227 c)
      (And (Not (ActualCivilFreedomRecognitionByCanon227 c)) (Not (ActualCivilFreedomUseByCanon227 c))) :=
  And.intro (And.intro lay common)
    (And.intro (fun h => notRecognized h.2.1) (fun h => notUsed h.2))
#print axioms worker1_c227_freedom_right_without_recognition_or_use

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c227_actual_recognition_same_freedom
    (c : CivilFreedomCase)
    (right : CivilFreedomByCanon227 c)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.recognition c.role.baptismalPerson.assessedAt)
    (recognized : c.recognizesFreedom c.recognition c.recognitionAuthority c.role.baptismalPerson.person c.civilPolity c.freedom c.civilAffair c.role.baptismalPerson.assessedAt) :
    ActualCivilFreedomRecognitionByCanon227 c :=
  And.intro right (And.intro occurred recognized)
#print axioms worker1_c227_actual_recognition_same_freedom

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c227_same_freedom_use_duty_without_actual_recognition
    (c : CivilFreedomCase)
    (right : CivilFreedomByCanon227 c)
    (usesFreedom : c.exerciseOfSameCivilFreedom c.exercise c.role.baptismalPerson.person c.civilPolity c.freedom c.civilAffair c.role.baptismalPerson.assessedAt)
    (notRecognized : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.recognition c.role.baptismalPerson.assessedAt)) :
    And (CivilFreedomUseDutyByCanon227 c) (Not (ActualCivilFreedomRecognitionByCanon227 c)) :=
  And.intro (And.intro right usesFreedom) (fun h => notRecognized h.2.1)
#print axioms worker1_c227_same_freedom_use_duty_without_actual_recognition

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c227_actual_use_gospel_care_magisterium_observance
    (c : CivilFreedomCase)
    (used : ActualCivilFreedomUseByCanon227 c)
    (gospel : c.takesCareActionImbuedWithGospel c.exercise c.role.baptismalPerson.person c.civilAffair c.role.baptismalPerson.assessedAt)
    (doctrine : c.attendsToDoctrineOfMagisterium c.exercise c.role.baptismalPerson.person c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt) :
    CivilFreedomCareObservedByCanon227 c :=
  And.intro used (And.intro gospel doctrine)
#print axioms worker1_c227_actual_use_gospel_care_magisterium_observance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c227_no_magisterial_attention_does_not_extinguish_right
    (c : CivilFreedomCase)
    (used : ActualCivilFreedomUseByCanon227 c)
    (_gospel : c.takesCareActionImbuedWithGospel c.exercise c.role.baptismalPerson.person c.civilAffair c.role.baptismalPerson.assessedAt)
    (omitted : Not (c.attendsToDoctrineOfMagisterium c.exercise c.role.baptismalPerson.person c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt)) :
    And (CivilFreedomByCanon227 c) (Not (CivilFreedomCareObservedByCanon227 c)) :=
  And.intro used.1.1 (fun h => omitted h.2.2)
#print axioms worker1_c227_no_magisterial_attention_does_not_extinguish_right

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c227_actual_own_opinion_misrepresentation_possible_violation
    (c : CivilFreedomCase)
    (used : ActualCivilFreedomUseByCanon227 c)
    (openQuestion : c.questionOpenToOpinion c.question c.civilAffair c.role.baptismalPerson.assessedAt)
    (opinion : c.expressesOwnOpinionOnQuestion c.exercise c.role.baptismalPerson.person c.question c.opinion c.role.baptismalPerson.assessedAt)
    (attribution : c.presentsOwnOpinionAsChurchDoctrine c.exercise c.role.baptismalPerson.person c.role.baptismalPerson.church c.question c.opinion c.role.baptismalPerson.assessedAt) :
    And (CivilFreedomByCanon227 c) (ActualOpinionAttributionViolationByCanon227 c) :=
  And.intro used.1.1 (And.intro (lay_opinion_must_not_be_falsely_attributed_to_church c used.1 openQuestion opinion)
    (And.intro used attribution))
#print axioms worker1_c227_actual_own_opinion_misrepresentation_possible_violation

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c227_own_opinion_without_doctrine_attribution_not_violation
    (c : CivilFreedomCase)
    (prohibition : OpinionAttributionProhibitionByCanon227 c)
    (notAttributed : Not (c.presentsOwnOpinionAsChurchDoctrine c.exercise c.role.baptismalPerson.person c.role.baptismalPerson.church c.question c.opinion c.role.baptismalPerson.assessedAt)) :
    And (OpinionAttributionProhibitionByCanon227 c) (Not (ActualOpinionAttributionViolationByCanon227 c)) :=
  And.intro prohibition (fun h => notAttributed h.2.2)
#print axioms worker1_c227_own_opinion_without_doctrine_attribution_not_violation

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c227_nonopinionable_question_outside_specific_prohibition
    (c : CivilFreedomCase)
    (notOpen : Not (c.questionOpenToOpinion c.question c.civilAffair c.role.baptismalPerson.assessedAt)) :
    Not (OpinionAttributionProhibitionByCanon227 c) :=
  fun h => notOpen h.2.1
#print axioms worker1_c227_nonopinionable_question_outside_specific_prohibition

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c227_other_action_does_not_establish_same_freedom_use
    (c : CivilFreedomCase)
    (other : Not (c.exerciseOfSameCivilFreedom c.exercise c.role.baptismalPerson.person c.civilPolity c.freedom c.civilAffair c.role.baptismalPerson.assessedAt)) :
    Not (CivilFreedomUseDutyByCanon227 c) :=
  fun h => other h.2
#print axioms worker1_c227_other_action_does_not_establish_same_freedom_use


-- CIC:228:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c228p1_eligible_without_actual_admission
    (c : LayOfficeAdmissionCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (suitable : c.foundSuitableFor c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt)
    (law : c.canExerciseAccordingToLaw c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.admission c.role.baptismalPerson.assessedAt)) :
    And (LayOfficeAdmissionByCanon228p1 c) (Not (ActualAdmissionBySacredPastorByCanon228p1 c)) :=
  And.intro (lay_office_requires_suitability_and_legal_openness c lay suitable law) (fun h => absent h.1)
#print axioms worker1_c228p1_eligible_without_actual_admission

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c228p1_office_and_function_each_eligible
    (c : LayOfficeAdmissionCase) (o : CanonLaw.Ontology.OfficeId) (f : String)
    (lay : LayClassificationByCanon207p1 c.role)
    (officeSuitable : c.foundSuitableFor c.role.baptismalPerson.person c.role.baptismalPerson.church (.office o) c.role.baptismalPerson.assessedAt)
    (officeLaw : c.canExerciseAccordingToLaw c.role.baptismalPerson.person c.role.baptismalPerson.church (.office o) c.role.baptismalPerson.assessedAt)
    (functionSuitable : c.foundSuitableFor c.role.baptismalPerson.person c.role.baptismalPerson.church (.function f) c.role.baptismalPerson.assessedAt)
    (functionLaw : c.canExerciseAccordingToLaw c.role.baptismalPerson.person c.role.baptismalPerson.church (.function f) c.role.baptismalPerson.assessedAt) :
    And (LayOfficeAdmissionByCanon228p1 {c with service := .office o})
      (LayOfficeAdmissionByCanon228p1 {c with service := .function f}) :=
  And.intro (And.intro lay (And.intro officeSuitable officeLaw))
    (And.intro lay (And.intro functionSuitable functionLaw))
#print axioms worker1_c228p1_office_and_function_each_eligible

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p1_not_found_suitable_no_eligibility
    (c : LayOfficeAdmissionCase)
    (notSuitable : Not (c.foundSuitableFor c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt)) :
    Not (LayOfficeAdmissionByCanon228p1 c) :=
  fun h => notSuitable h.2.1
#print axioms worker1_c228p1_not_found_suitable_no_eligibility

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p1_service_not_lawfully_exercisable_no_eligibility
    (c : LayOfficeAdmissionCase)
    (noLaw : Not (c.canExerciseAccordingToLaw c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt)) :
    Not (LayOfficeAdmissionByCanon228p1 c) :=
  fun h => noLaw h.2.2
#print axioms worker1_c228p1_service_not_lawfully_exercisable_no_eligibility

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p1_qualified_actual_same_service_admission
    (c : LayOfficeAdmissionCase)
    (eligible : LayOfficeAdmissionByCanon228p1 c)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.admission c.role.baptismalPerson.assessedAt)
    (pastor : c.sacredPastorAt c.pastor c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt)
    (admitted : c.admittedToService c.admission c.pastor c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt)
    (competence : c.competentToAdmitToService c.pastor c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt) :
    QualifiedAdmissionPerformedByCanon228p1 c :=
  And.intro eligible (And.intro (And.intro occurred (And.intro pastor admitted)) competence)
#print axioms worker1_c228p1_qualified_actual_same_service_admission

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p1_incompetent_actual_pastor_no_qualified_admission
    (c : LayOfficeAdmissionCase)
    (actual : ActualAdmissionBySacredPastorByCanon228p1 c)
    (noCompetence : Not (c.competentToAdmitToService c.pastor c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt)) :
    And (ActualAdmissionBySacredPastorByCanon228p1 c) (Not (QualifiedAdmissionPerformedByCanon228p1 c)) :=
  And.intro actual (fun h => noCompetence h.2.2)
#print axioms worker1_c228p1_incompetent_actual_pastor_no_qualified_admission

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p1_different_service_admission_not_matched
    (c : LayOfficeAdmissionCase)
    (notAdmittedToThis : Not (c.admittedToService c.admission c.pastor c.role.baptismalPerson.person c.role.baptismalPerson.church c.service c.role.baptismalPerson.assessedAt)) :
    Not (ActualAdmissionBySacredPastorByCanon228p1 c) :=
  fun h => notAdmittedToThis h.2.2
#print axioms worker1_c228p1_different_service_admission_not_matched


-- CIC:228:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c228p2_direct_qualified_expert_no_actual_assistance_required
    (c : LayAdvisoryCase)
    (_expert : c.advisoryRole = .expert)
    (direct : c.setting = .direct)
    (lay : LayClassificationByCanon207p1 c.role)
    (knowledge : c.possessesRequiredKnowledge c.role.baptismalPerson.person c.subject c.advisoryRole c.role.baptismalPerson.assessedAt)
    (prudence : c.possessesRequiredPrudence c.role.baptismalPerson.person c.subject c.advisoryRole c.role.baptismalPerson.assessedAt)
    (integrity : c.possessesRequiredIntegrity c.role.baptismalPerson.person c.subject c.advisoryRole c.role.baptismalPerson.assessedAt)
    (pastor : c.churchPastorAt c.pastor c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.assistance c.role.baptismalPerson.assessedAt)) :
    And (QualifiedLayPastoralAssistanceByCanon228p2 c) (Not (QualifiedLayPastoralAssistancePerformedByCanon228p2 c)) := by
  have setting : LayAdvisorySettingSupportedByCanon228p2 c := by simp [LayAdvisorySettingSupportedByCanon228p2, direct]
  exact And.intro (qualified_laypersons_can_assist_as_experts_or_advisors c (And.intro lay (And.intro knowledge (And.intro prudence integrity))) pastor setting)
    (fun h => absent h.2.1)
#print axioms worker1_c228p2_direct_qualified_expert_no_actual_assistance_required

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p2_council_advisor_with_specific_legal_route
    (c : LayAdvisoryCase) (council : CanonLaw.Ontology.InstitutionId)
    (_advisor : c.advisoryRole = .advisor)
    (inCouncil : c.setting = .council council)
    (qualification : LayAdvisorQualificationByCanon228p2 c)
    (pastor : c.churchPastorAt c.pastor c.role.baptismalPerson.church c.role.baptismalPerson.assessedAt)
    (legal : c.councilAssistanceAccordingToLaw council c.role.baptismalPerson.person c.pastor c.subject c.advisoryRole c.role.baptismalPerson.assessedAt) :
    QualifiedLayPastoralAssistanceByCanon228p2 c := by
  have setting : LayAdvisorySettingSupportedByCanon228p2 c := by
    simpa [LayAdvisorySettingSupportedByCanon228p2, inCouncil] using legal
  exact qualified_laypersons_can_assist_as_experts_or_advisors c qualification pastor setting
#print axioms worker1_c228p2_council_advisor_with_specific_legal_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p2_council_outside_law_not_this_qualified_route
    (c : LayAdvisoryCase) (council : CanonLaw.Ontology.InstitutionId)
    (inCouncil : c.setting = .council council)
    (qualification : LayAdvisorQualificationByCanon228p2 c)
    (notLegal : Not (c.councilAssistanceAccordingToLaw council c.role.baptismalPerson.person c.pastor c.subject c.advisoryRole c.role.baptismalPerson.assessedAt)) :
    And (LayAdvisorQualificationByCanon228p2 c) (Not (QualifiedLayPastoralAssistanceByCanon228p2 c)) := by
  constructor
  exact qualification
  intro h
  apply notLegal
  simpa [LayAdvisorySettingSupportedByCanon228p2, inCouncil] using h.2.2
#print axioms worker1_c228p2_council_outside_law_not_this_qualified_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p2_missing_required_integrity_blocks_qualification
    (c : LayAdvisoryCase)
    (noIntegrity : Not (c.possessesRequiredIntegrity c.role.baptismalPerson.person c.subject c.advisoryRole c.role.baptismalPerson.assessedAt)) :
    Not (LayAdvisorQualificationByCanon228p2 c) :=
  fun h => noIntegrity h.2.2.2
#print axioms worker1_c228p2_missing_required_integrity_blocks_qualification

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p2_missing_knowledge_or_prudence_blocks_qualification
    (c : LayAdvisoryCase)
    (missing : Or (Not (c.possessesRequiredKnowledge c.role.baptismalPerson.person c.subject c.advisoryRole c.role.baptismalPerson.assessedAt))
      (Not (c.possessesRequiredPrudence c.role.baptismalPerson.person c.subject c.advisoryRole c.role.baptismalPerson.assessedAt))) :
    Not (LayAdvisorQualificationByCanon228p2 c) := by
  intro h
  rcases missing with noKnowledge | noPrudence
  exact noKnowledge h.2.1
  exact noPrudence h.2.2.1
#print axioms worker1_c228p2_missing_knowledge_or_prudence_blocks_qualification

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p2_actual_qualified_matched_assistance
    (c : LayAdvisoryCase)
    (qualified : QualifiedLayPastoralAssistanceByCanon228p2 c)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.assistance c.role.baptismalPerson.assessedAt)
    (matched : c.actuallyAssistsPastor c.assistance c.role.baptismalPerson.person c.pastor c.role.baptismalPerson.church c.subject c.advisoryRole c.setting c.role.baptismalPerson.assessedAt) :
    QualifiedLayPastoralAssistancePerformedByCanon228p2 c :=
  And.intro qualified (And.intro occurred matched)
#print axioms worker1_c228p2_actual_qualified_matched_assistance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c228p2_other_assistance_does_not_count_as_this_role
    (c : LayAdvisoryCase)
    (other : Not (c.actuallyAssistsPastor c.assistance c.role.baptismalPerson.person c.pastor c.role.baptismalPerson.church c.subject c.advisoryRole c.setting c.role.baptismalPerson.assessedAt)) :
    Not (ActualLayPastoralAssistanceByCanon228p2 c) :=
  fun h => other h.2
#print axioms worker1_c228p2_other_assistance_does_not_count_as_this_role


-- CIC:229:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c229p1_right_and_duty_without_actual_acquisition
    (c : LayDoctrineFormationCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.acquisition c.role.baptismalPerson.assessedAt)) :
    And (And (DoctrineFormationRightByCanon229p1 c) (DoctrineFormationDutyByCanon229p1 c))
      (Not (ActualDoctrineKnowledgeAcquisitionByCanon229p1 c)) :=
  And.intro (And.intro lay lay) (fun h => absent h.2.1)
#print axioms worker1_c229p1_right_and_duty_without_actual_acquisition

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p1_adapted_knowledge_both_capacity_and_condition
    (c : LayDoctrineFormationCase)
    (scope : DoctrineFormationByCanon229p1 c)
    (doctrine : c.christianDoctrineKnowledge c.role.baptismalPerson.church c.knowledge)
    (capacity : c.knowledgeAppropriateToCapacity c.role.baptismalPerson.person c.knowledge c.role.baptismalPerson.assessedAt)
    (condition : c.knowledgeAppropriateToCondition c.role.baptismalPerson.person c.role.baptismalPerson.condition c.knowledge c.role.baptismalPerson.assessedAt) :
    AdaptedDoctrineKnowledgeByCanon229p1 c :=
  And.intro scope (And.intro doctrine (And.intro capacity condition))
#print axioms worker1_c229p1_adapted_knowledge_both_capacity_and_condition

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p1_missing_capacity_or_condition_blocks_specific_knowledge
    (c : LayDoctrineFormationCase)
    (scope : DoctrineFormationByCanon229p1 c)
    (missing : Or (Not (c.knowledgeAppropriateToCapacity c.role.baptismalPerson.person c.knowledge c.role.baptismalPerson.assessedAt))
      (Not (c.knowledgeAppropriateToCondition c.role.baptismalPerson.person c.role.baptismalPerson.condition c.knowledge c.role.baptismalPerson.assessedAt))) :
    And (DoctrineFormationDutyByCanon229p1 c) (Not (AdaptedDoctrineKnowledgeByCanon229p1 c)) := by
  constructor
  exact scope
  intro h
  rcases missing with capacity | condition
  exact capacity h.2.2.1
  exact condition h.2.2.2
#print axioms worker1_c229p1_missing_capacity_or_condition_blocks_specific_knowledge

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p1_four_source_purposes_without_actual_acquisition
    (c : LayDoctrineFormationCase)
    (adapted : AdaptedDoctrineKnowledgeByCanon229p1 c)
    (life : c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .livingAccordingToDoctrine c.role.baptismalPerson.assessedAt)
    (announce : c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .proclaimingDoctrine c.role.baptismalPerson.assessedAt)
    (defense : c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .defendingDoctrineWhenNeeded c.role.baptismalPerson.assessedAt)
    (apostolate : c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .apostolicParticipation c.role.baptismalPerson.assessedAt)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.acquisition c.role.baptismalPerson.assessedAt)) :
    And (DoctrineFormationPurposesByCanon229p1 c) (Not (ActualDoctrineKnowledgeAcquisitionByCanon229p1 c)) :=
  And.intro (And.intro adapted (And.intro life (And.intro announce (And.intro defense apostolate)))) (fun h => absent h.2.1)
#print axioms worker1_c229p1_four_source_purposes_without_actual_acquisition

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p1_missing_apostolic_aim_not_complete_purposes
    (c : LayDoctrineFormationCase)
    (adapted : AdaptedDoctrineKnowledgeByCanon229p1 c)
    (_life : c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .livingAccordingToDoctrine c.role.baptismalPerson.assessedAt)
    (_announce : c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .proclaimingDoctrine c.role.baptismalPerson.assessedAt)
    (_defense : c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .defendingDoctrineWhenNeeded c.role.baptismalPerson.assessedAt)
    (noApostolate : Not (c.knowledgePreparesForAim c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge .apostolicParticipation c.role.baptismalPerson.assessedAt)) :
    And (AdaptedDoctrineKnowledgeByCanon229p1 c) (Not (DoctrineFormationPurposesByCanon229p1 c)) :=
  And.intro adapted (fun h => noApostolate h.2.2.2.2)
#print axioms worker1_c229p1_missing_apostolic_aim_not_complete_purposes

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p1_actual_acquisition_identified_knowledge
    (c : LayDoctrineFormationCase)
    (adapted : AdaptedDoctrineKnowledgeByCanon229p1 c)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.acquisition c.role.baptismalPerson.assessedAt)
    (acquired : c.acquiredKnowledge c.acquisition c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge c.role.baptismalPerson.assessedAt) :
    ActualDoctrineKnowledgeAcquisitionByCanon229p1 c :=
  And.intro adapted (And.intro occurred acquired)
#print axioms worker1_c229p1_actual_acquisition_identified_knowledge

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p1_unrelated_acquisition_no_same_knowledge_result
    (c : LayDoctrineFormationCase)
    (notAcquired : Not (c.acquiredKnowledge c.acquisition c.role.baptismalPerson.person c.role.baptismalPerson.church c.knowledge c.role.baptismalPerson.assessedAt)) :
    Not (ActualDoctrineKnowledgeAcquisitionByCanon229p1 c) :=
  fun h => notAcquired h.2.2
#print axioms worker1_c229p1_unrelated_acquisition_no_same_knowledge_result


-- CIC:229:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c229p2_general_right_without_actual_study_or_degree
    (c : SacredStudiesCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (noLecture : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.lecture c.role.baptismalPerson.assessedAt))
    (noDegree : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.degreeAward c.role.baptismalPerson.assessedAt)) :
    And (SacredStudiesByCanon229p2 c)
      (And (Not (ActualSacredLectureAttendanceByCanon229p2 c)) (Not (ActualSacredDegreeConferralByCanon229p2 c))) :=
  And.intro lay (And.intro (fun h => noLecture h.2.1) (fun h => noDegree h.1))
#print axioms worker1_c229p2_general_right_without_actual_study_or_degree

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p2_each_three_eligible_teaching_institution_types
    (c : SacredStudiesCase)
    (scope : SacredStudiesByCanon229p2 c)
    (taught : c.teachesFullerSacredScienceKnowledge c.teachingInstitution c.program c.sacredScience c.role.baptismalPerson.assessedAt)
    (university : c.recognizedInstitutionKind c.teachingInstitution .ecclesiasticalUniversity c.role.baptismalPerson.assessedAt)
    (faculty : c.recognizedInstitutionKind c.teachingInstitution .ecclesiasticalFaculty c.role.baptismalPerson.assessedAt)
    (institute : c.recognizedInstitutionKind c.teachingInstitution .instituteOfReligiousSciences c.role.baptismalPerson.assessedAt) :
    And (SacredStudiesInstitutionalScopeByCanon229p2 {c with institutionKind := .ecclesiasticalUniversity})
      (And (SacredStudiesInstitutionalScopeByCanon229p2 {c with institutionKind := .ecclesiasticalFaculty})
        (SacredStudiesInstitutionalScopeByCanon229p2 {c with institutionKind := .instituteOfReligiousSciences})) :=
  And.intro (And.intro scope (And.intro university taught))
    (And.intro (And.intro scope (And.intro faculty taught)) (And.intro scope (And.intro institute taught)))
#print axioms worker1_c229p2_each_three_eligible_teaching_institution_types

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p2_missing_recognized_institution_blocks_route_not_right
    (c : SacredStudiesCase)
    (right : SacredStudiesByCanon229p2 c)
    (notKind : Not (c.recognizedInstitutionKind c.teachingInstitution c.institutionKind c.role.baptismalPerson.assessedAt)) :
    And (SacredStudiesByCanon229p2 c) (Not (SacredStudiesInstitutionalScopeByCanon229p2 c)) :=
  And.intro right (fun h => notKind h.2.1)
#print axioms worker1_c229p2_missing_recognized_institution_blocks_route_not_right

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p2_attend_lecture_without_degree_route
    (c : SacredStudiesCase)
    (scope : SacredStudiesInstitutionalScopeByCanon229p2 c)
    (event : c.role.baptismalPerson.facts.facts.eventOccurred c.lecture c.role.baptismalPerson.assessedAt)
    (attends : c.attendsLecture c.lecture c.role.baptismalPerson.person c.teachingInstitution c.program c.sacredScience c.role.baptismalPerson.assessedAt)
    (notOffered : Not (c.academicDegreeRouteThroughProgram c.teachingInstitution c.awardingInstitution c.program c.sacredScience c.degree c.role.baptismalPerson.assessedAt)) :
    And (ActualSacredLectureAttendanceByCanon229p2 c) (Not (SacredDegreePursuitRightByCanon229p2 c)) :=
  And.intro (And.intro scope (And.intro event attends)) (fun h => notOffered h.2)
#print axioms worker1_c229p2_attend_lecture_without_degree_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p2_degree_pursuit_right_without_award
    (c : SacredStudiesCase)
    (scope : SacredStudiesInstitutionalScopeByCanon229p2 c)
    (route : c.academicDegreeRouteThroughProgram c.teachingInstitution c.awardingInstitution c.program c.sacredScience c.degree c.role.baptismalPerson.assessedAt)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.degreeAward c.role.baptismalPerson.assessedAt)) :
    And (And (SacredLectureAttendanceRightByCanon229p2 c) (SacredDegreePursuitRightByCanon229p2 c))
      (Not (ActualSacredDegreeConferralByCanon229p2 c)) :=
  And.intro (layperson_may_acquire_fuller_sacred_studies c scope route) (fun h => absent h.1)
#print axioms worker1_c229p2_degree_pursuit_right_without_award

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p2_qualified_actual_degree_conferral
    (c : SacredStudiesCase)
    (pursuit : SacredDegreePursuitRightByCanon229p2 c)
    (conditions : c.applicableAcademicDegreeConditionsMet c.role.baptismalPerson.person c.teachingInstitution c.awardingInstitution c.program c.sacredScience c.degree c.role.baptismalPerson.assessedAt)
    (competence : c.competentDegreeAwardingInstitution c.awardingInstitution c.sacredScience c.degree c.role.baptismalPerson.assessedAt)
    (event : c.role.baptismalPerson.facts.facts.eventOccurred c.degreeAward c.role.baptismalPerson.assessedAt)
    (granted : c.degreeGranted c.degreeAward c.awardingInstitution c.role.baptismalPerson.person c.teachingInstitution c.program c.sacredScience c.degree c.role.baptismalPerson.assessedAt) :
    QualifiedSacredDegreeConferralByCanon229p2 c :=
  And.intro pursuit (And.intro conditions (And.intro competence (And.intro event granted)))
#print axioms worker1_c229p2_qualified_actual_degree_conferral

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p2_actual_grant_without_requirements_not_qualified
    (c : SacredStudiesCase)
    (pursuit : SacredDegreePursuitRightByCanon229p2 c)
    (actual : ActualSacredDegreeConferralByCanon229p2 c)
    (missing : Or (Not (c.applicableAcademicDegreeConditionsMet c.role.baptismalPerson.person c.teachingInstitution c.awardingInstitution c.program c.sacredScience c.degree c.role.baptismalPerson.assessedAt))
      (Not (c.competentDegreeAwardingInstitution c.awardingInstitution c.sacredScience c.degree c.role.baptismalPerson.assessedAt))) :
    And (And (SacredDegreePursuitRightByCanon229p2 c) (ActualSacredDegreeConferralByCanon229p2 c))
      (Not (QualifiedSacredDegreeConferralByCanon229p2 c)) := by
  constructor
  exact And.intro pursuit actual
  intro h
  rcases missing with prerequisites | authority
  exact prerequisites h.2.1
  exact authority h.2.2.1
#print axioms worker1_c229p2_actual_grant_without_requirements_not_qualified

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p2_different_program_lecture_not_this_attendance
    (c : SacredStudiesCase)
    (other : Not (c.attendsLecture c.lecture c.role.baptismalPerson.person c.teachingInstitution c.program c.sacredScience c.role.baptismalPerson.assessedAt)) :
    Not (ActualSacredLectureAttendanceByCanon229p2 c) :=
  fun h => other h.2.2
#print axioms worker1_c229p2_different_program_lecture_not_this_attendance


-- CIC:229:p3@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c229p3_eligible_without_actual_teaching_mandate
    (c : SacredTeachingMandateCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (sacred : c.sacredScience c.teachingInstitution c.science)
    (determined : c.requisitesForSuitabilityDetermined c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt)
    (suitable : c.requisiteSuitabilityPrescriptsObserved c.role.baptismalPerson.person c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.mandate c.role.baptismalPerson.assessedAt)) :
    And (TeachingMandateByCanon229p3 c) (Not (ActualTeachingMandateReceiptByCanon229p3 c)) :=
  And.intro (sacred_teaching_mandate_requires_suitability c lay sacred determined suitable) (fun h => absent h.1)
#print axioms worker1_c229p3_eligible_without_actual_teaching_mandate

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p3_undetermined_requirements_no_eligibility
    (c : SacredTeachingMandateCase)
    (notDetermined : Not (c.requisitesForSuitabilityDetermined c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt)) :
    Not (TeachingMandateByCanon229p3 c) :=
  fun h => notDetermined h.2.2.1
#print axioms worker1_c229p3_undetermined_requirements_no_eligibility

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p3_unsatisfied_requirements_no_eligibility
    (c : SacredTeachingMandateCase)
    (notSuitable : Not (c.requisiteSuitabilityPrescriptsObserved c.role.baptismalPerson.person c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt)) :
    Not (TeachingMandateByCanon229p3 c) :=
  fun h => notSuitable h.2.2.2
#print axioms worker1_c229p3_unsatisfied_requirements_no_eligibility

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p3_actual_legitimate_mandate_received_same_scope
    (c : SacredTeachingMandateCase)
    (eligible : TeachingMandateByCanon229p3 c)
    (legitimate : c.legitimateEcclesiasticalMandatingAuthority c.authority c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt)
    (actual : c.role.baptismalPerson.facts.facts.eventOccurred c.mandate c.role.baptismalPerson.assessedAt)
    (received : c.receivedTeachingMandateFrom c.mandate c.role.baptismalPerson.person c.authority c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt) :
    QualifiedTeachingMandateReceiptByCanon229p3 c :=
  And.intro eligible (And.intro legitimate (And.intro actual received))
#print axioms worker1_c229p3_actual_legitimate_mandate_received_same_scope

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p3_actual_receipt_from_nonlegitimate_authority_not_qualified
    (c : SacredTeachingMandateCase)
    (eligible : TeachingMandateByCanon229p3 c)
    (actual : ActualTeachingMandateReceiptByCanon229p3 c)
    (notLegitimate : Not (c.legitimateEcclesiasticalMandatingAuthority c.authority c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt)) :
    And (And (TeachingMandateByCanon229p3 c) (ActualTeachingMandateReceiptByCanon229p3 c))
      (Not (QualifiedTeachingMandateReceiptByCanon229p3 c)) :=
  And.intro (And.intro eligible actual) (fun h => notLegitimate h.2.1)
#print axioms worker1_c229p3_actual_receipt_from_nonlegitimate_authority_not_qualified

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c229p3_different_scope_receipt_no_actual_matching_mandate
    (c : SacredTeachingMandateCase)
    (other : Not (c.receivedTeachingMandateFrom c.mandate c.role.baptismalPerson.person c.authority c.teachingInstitution c.science c.teachingScope c.role.baptismalPerson.assessedAt)) :
    Not (ActualTeachingMandateReceiptByCanon229p3 c) :=
  fun h => other h.2
#print axioms worker1_c229p3_different_scope_receipt_no_actual_matching_mandate


-- CIC:230:p1@CIC:230:p1:spiritus_domini_2021

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c230p1_2021_female_male_unclassified_same_eligibility
    (c : StableLayMinistryCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (decree : c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church c.decree c.ministry c.role.baptismalPerson.assessedAt)
    (age : c.ageMeetsDecree c.conference c.decree c.ministry (c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) c.role.baptismalPerson.assessedAt)
    (qualities : c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree c.ministry c.role.baptismalPerson.assessedAt) :
    And (StableLectorAcolyteBySpiritusDomini2021 {c with candidateSex := .female})
      (And (StableLectorAcolyteBySpiritusDomini2021 {c with candidateSex := .male})
        (StableLectorAcolyteBySpiritusDomini2021 {c with candidateSex := .unclassified})) :=
  And.intro (And.intro lay (And.intro decree (And.intro age qualities)))
    (And.intro (And.intro lay (And.intro decree (And.intro age qualities))) (And.intro lay (And.intro decree (And.intro age qualities))))
#print axioms worker1_c230p1_2021_female_male_unclassified_same_eligibility

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c230p1_2021_female_candidate_both_ministries_under_same_scope
    (c : StableLayMinistryCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (lectorDecree : c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church c.decree .lector c.role.baptismalPerson.assessedAt)
    (lectorAge : c.ageMeetsDecree c.conference c.decree .lector (c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) c.role.baptismalPerson.assessedAt)
    (lectorQual : c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree .lector c.role.baptismalPerson.assessedAt)
    (acolyteDecree : c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church c.decree .acolyte c.role.baptismalPerson.assessedAt)
    (acolyteAge : c.ageMeetsDecree c.conference c.decree .acolyte (c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) c.role.baptismalPerson.assessedAt)
    (acolyteQual : c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree .acolyte c.role.baptismalPerson.assessedAt) :
    And (StableLectorAcolyteBySpiritusDomini2021 {c with candidateSex := .female, ministry := .lector})
      (StableLectorAcolyteBySpiritusDomini2021 {c with candidateSex := .female, ministry := .acolyte}) :=
  And.intro (And.intro lay (And.intro lectorDecree (And.intro lectorAge lectorQual)))
    (And.intro lay (And.intro acolyteDecree (And.intro acolyteAge acolyteQual)))
#print axioms worker1_c230p1_2021_female_candidate_both_ministries_under_same_scope

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c230p1_2021_exact_threshold_in_supplied_minimum_age_policy
    (c : StableLayMinistryCase) (minimum : Nat)
    (lay : LayClassificationByCanon207p1 c.role)
    (decree : c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church c.decree c.ministry c.role.baptismalPerson.assessedAt)
    (policy : forall n, c.ageMeetsDecree c.conference c.decree c.ministry n c.role.baptismalPerson.assessedAt <-> minimum <= n)
    (atThreshold : c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt = minimum)
    (qualities : c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree c.ministry c.role.baptismalPerson.assessedAt) :
    StableLectorAcolyteBySpiritusDomini2021 c := by
  have atLeast : minimum <= c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt := by simp [atThreshold]
  have age : c.ageMeetsDecree c.conference c.decree c.ministry (c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) c.role.baptismalPerson.assessedAt :=
    (policy _).2 atLeast
  exact spiritus_domini_2021_qualification_requires_conference_decree_age_and_qualities c lay decree age qualities
#print axioms worker1_c230p1_2021_exact_threshold_in_supplied_minimum_age_policy

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_2021_below_supplied_minimum_age_no_eligibility
    (c : StableLayMinistryCase) (minimum : Nat)
    (policy : forall n, c.ageMeetsDecree c.conference c.decree c.ministry n c.role.baptismalPerson.assessedAt <-> minimum <= n)
    (below : c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt < minimum) :
    Not (StableLectorAcolyteBySpiritusDomini2021 c) :=
  fun h => Nat.not_lt_of_ge ((policy _).1 h.2.2.1) below
#print axioms worker1_c230p1_2021_below_supplied_minimum_age_no_eligibility

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_2021_missing_qualities_no_eligibility
    (c : StableLayMinistryCase)
    (noQualities : Not (c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree c.ministry c.role.baptismalPerson.assessedAt)) :
    Not (StableLectorAcolyteBySpiritusDomini2021 c) :=
  fun h => noQualities h.2.2.2
#print axioms worker1_c230p1_2021_missing_qualities_no_eligibility

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_2021_eligibility_independent_of_actual_institution
    (c : StableLayMinistryCase)
    (eligible : StableLectorAcolyteBySpiritusDomini2021 c)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.conferralEvent c.role.baptismalPerson.assessedAt)) :
    And (StableLectorAcolyteBySpiritusDomini2021 c) (Not (QualifiedStableMinistryConferralBySpiritusDomini2021 c)) :=
  And.intro eligible (fun h => absent h.2.2.2.1)
#print axioms worker1_c230p1_2021_eligibility_independent_of_actual_institution

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_2021_actual_qualified_institution_same_rite_ministry
    (c : StableLayMinistryCase)
    (eligible : StableLectorAcolyteBySpiritusDomini2021 c)
    (rite : c.prescribedLiturgicalRiteFor c.role.baptismalPerson.church c.ministry c.rite c.role.baptismalPerson.assessedAt)
    (authority : c.competentToInstitute c.institutingAuthority c.role.baptismalPerson.church c.ministry c.role.baptismalPerson.assessedAt)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.conferralEvent c.role.baptismalPerson.assessedAt)
    (conferral : c.stableConferralByRite c.conferralEvent c.institutingAuthority c.role.baptismalPerson.person
      c.role.baptismalPerson.church c.ministry c.rite c.role.baptismalPerson.assessedAt) :
    QualifiedStableMinistryConferralBySpiritusDomini2021 c :=
  And.intro eligible (And.intro rite (And.intro authority (And.intro occurred conferral)))
#print axioms worker1_c230p1_2021_actual_qualified_institution_same_rite_ministry

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_2021_actual_without_prescribed_rite_not_qualified
    (c : StableLayMinistryCase)
    (actual : ActualStableMinistryConferralByCanon230p1 c)
    (notRite : Not (c.prescribedLiturgicalRiteFor c.role.baptismalPerson.church c.ministry c.rite c.role.baptismalPerson.assessedAt)) :
    And (ActualStableMinistryConferralByCanon230p1 c) (Not (QualifiedStableMinistryConferralBySpiritusDomini2021 c)) :=
  And.intro actual (fun h => notRite h.2.1)
#print axioms worker1_c230p1_2021_actual_without_prescribed_rite_not_qualified

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_2021_only_conferral_basis_excludes_support_and_remuneration
    (c : StableLayMinistryCase)
    (qualified : QualifiedStableMinistryConferralBySpiritusDomini2021 c) :
    And (And (FinancialEntitlementExcludedBySpiritusDomini2021 c .conferralAlone .support)
      (FinancialEntitlementExcludedBySpiritusDomini2021 c .conferralAlone .remuneration))
      (And (Not (FinancialEntitlementExcludedBySpiritusDomini2021 c .independentBasis .support))
        (Not (FinancialEntitlementExcludedBySpiritusDomini2021 c .independentBasis .remuneration))) := by
  constructor
  exact And.intro (.conferralAlone .support qualified) (.conferralAlone .remuneration qualified)
  constructor
  intro h
  cases h
  intro h
  cases h
#print axioms worker1_c230p1_2021_only_conferral_basis_excludes_support_and_remuneration


-- CIC:230:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_archive_current_text_matches_2021_rule
    (c : StableLayMinistryCase) :
    StableLectorAcolyteByCanon230p1 c <-> StableLectorAcolyteBySpiritusDomini2021 c :=
  archive_2021_stable_ministry_matches_spiritus_domini c
#print axioms worker1_c230p1_archive_current_text_matches_2021_rule

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c230p1_archive_female_eligibility_both_ministries
    (c : StableLayMinistryCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (lectorDecree : c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church c.decree .lector c.role.baptismalPerson.assessedAt)
    (lectorAge : c.ageMeetsDecree c.conference c.decree .lector (c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) c.role.baptismalPerson.assessedAt)
    (lectorQual : c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree .lector c.role.baptismalPerson.assessedAt)
    (acolyteDecree : c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church c.decree .acolyte c.role.baptismalPerson.assessedAt)
    (acolyteAge : c.ageMeetsDecree c.conference c.decree .acolyte (c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) c.role.baptismalPerson.assessedAt)
    (acolyteQual : c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree .acolyte c.role.baptismalPerson.assessedAt) :
    And (StableLectorAcolyteByCanon230p1 {c with candidateSex := .female, ministry := .lector})
      (StableLectorAcolyteByCanon230p1 {c with candidateSex := .female, ministry := .acolyte}) :=
  And.intro (And.intro lay (And.intro lectorDecree (And.intro lectorAge lectorQual)))
    (And.intro lay (And.intro acolyteDecree (And.intro acolyteAge acolyteQual)))
#print axioms worker1_c230p1_archive_female_eligibility_both_ministries

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_archive_missing_age_or_qualities_no_eligibility
    (c : StableLayMinistryCase)
    (missing : Or (Not (c.ageMeetsDecree c.conference c.decree c.ministry
      (c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt) c.role.baptismalPerson.assessedAt))
      (Not (c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree c.ministry c.role.baptismalPerson.assessedAt))) :
    Not (StableLectorAcolyteByCanon230p1 c) := by
  intro h
  rcases missing with age | qualities
  exact age h.2.2.1
  exact qualities h.2.2.2
#print axioms worker1_c230p1_archive_missing_age_or_qualities_no_eligibility

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_archive_eligibility_without_actual_institution
    (c : StableLayMinistryCase)
    (eligible : StableLectorAcolyteByCanon230p1 c)
    (absent : Not (c.role.baptismalPerson.facts.facts.eventOccurred c.conferralEvent c.role.baptismalPerson.assessedAt)) :
    And (StableLectorAcolyteByCanon230p1 c) (Not (QualifiedStableMinistryConferralBySpiritusDomini2021 c)) :=
  And.intro eligible (fun h => absent h.2.2.2.1)
#print axioms worker1_c230p1_archive_eligibility_without_actual_institution

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_archive_actual_prescribed_rite_and_competence
    (c : StableLayMinistryCase)
    (eligible : StableLectorAcolyteByCanon230p1 c)
    (rite : c.prescribedLiturgicalRiteFor c.role.baptismalPerson.church c.ministry c.rite c.role.baptismalPerson.assessedAt)
    (authority : c.competentToInstitute c.institutingAuthority c.role.baptismalPerson.church c.ministry c.role.baptismalPerson.assessedAt)
    (actual : ActualStableMinistryConferralByCanon230p1 c) :
    QualifiedStableMinistryConferralBySpiritusDomini2021 c :=
  And.intro eligible (And.intro rite (And.intro authority actual))
#print axioms worker1_c230p1_archive_actual_prescribed_rite_and_competence

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p1_archive_conferral_alone_financial_denial_scoped
    (c : StableLayMinistryCase)
    (eligible : StableLectorAcolyteByCanon230p1 c)
    (rite : c.prescribedLiturgicalRiteFor c.role.baptismalPerson.church c.ministry c.rite c.role.baptismalPerson.assessedAt)
    (authority : c.competentToInstitute c.institutingAuthority c.role.baptismalPerson.church c.ministry c.role.baptismalPerson.assessedAt)
    (actual : ActualStableMinistryConferralByCanon230p1 c) :
    And (And (FinancialEntitlementExcludedBySpiritusDomini2021 c .conferralAlone .support)
      (FinancialEntitlementExcludedBySpiritusDomini2021 c .conferralAlone .remuneration))
      (And (Not (FinancialEntitlementExcludedBySpiritusDomini2021 c .independentBasis .support))
        (Not (FinancialEntitlementExcludedBySpiritusDomini2021 c .independentBasis .remuneration))) := by
  have qualified : QualifiedStableMinistryConferralBySpiritusDomini2021 c :=
    And.intro eligible (And.intro rite (And.intro authority actual))
  constructor
  exact And.intro (.conferralAlone .support qualified) (.conferralAlone .remuneration qualified)
  constructor
  intro h
  cases h
  intro h
  cases h
#print axioms worker1_c230p1_archive_conferral_alone_financial_denial_scoped


-- CIC:230:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c230p2_lector_permission_without_performance
    (c : TemporaryLiturgicalCase)
    (lay : LayClassificationByCanon207p1 c.role)
    (fn : c.function = .lector)
    (action : c.actionInDiocese c.liturgicalAction c.diocese c.role.baptismalPerson.assessedAt)
    (deputation : ActualTemporaryDesignationByCanon230p2 c)
    (absent : Not (ActualTemporaryLiturgicalFunctionByCanon230p2 c)) :
    TemporaryLiturgicalFunctionByCanon230p2 c ∧ Not (ActualTemporaryLiturgicalFunctionByCanon230p2 c) :=
  ⟨Or.inl ⟨lay, fn, action, deputation⟩, absent⟩
#print axioms worker1_c230p2_lector_permission_without_performance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p2_lector_without_matching_deputation_no_permission
    (c : TemporaryLiturgicalCase) (fn : c.function = .lector)
    (absent : Not (c.temporaryDesignationFor c.designation c.designatingAuthority c.role.baptismalPerson.person
      c.diocese c.liturgicalAction c.function c.designationAt c.role.baptismalPerson.assessedAt)) :
    Not (TemporaryLiturgicalFunctionByCanon230p2 c) := by
  intro permit
  rcases permit with h | h
  · exact absent h.2.2.2.2.2.2
  · have bad := h.2.2.2
    simp [fn] at bad
#print axioms worker1_c230p2_lector_without_matching_deputation_no_permission

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c230p2_commentator_cantor_scoped_lawfulness
    (c : TemporaryLiturgicalCase) (lay : LayClassificationByCanon207p1 c.role)
    (action : c.actionInDiocese c.liturgicalAction c.diocese c.role.baptismalPerson.assessedAt)
    (commentator : c.functionPermittedByLaw c.role.baptismalPerson.person c.diocese c.liturgicalAction .commentator c.role.baptismalPerson.assessedAt)
    (cantor : c.functionPermittedByLaw c.role.baptismalPerson.person c.diocese c.liturgicalAction .cantor c.role.baptismalPerson.assessedAt) :
    TemporaryLiturgicalFunctionByCanon230p2 {c with function := .commentator} ∧
    TemporaryLiturgicalFunctionByCanon230p2 {c with function := .cantor} :=
  ⟨Or.inr ⟨lay, action, commentator, True.intro⟩, Or.inr ⟨lay, action, cantor, True.intro⟩⟩
#print axioms worker1_c230p2_commentator_cantor_scoped_lawfulness

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p2_other_function_cannot_bypass_classification
    (c : TemporaryLiturgicalCase) (name : String) (fn : c.function = .other name)
    (absent : Not (c.otherFunctionDistinct name c.liturgicalAction c.role.baptismalPerson.assessedAt)) :
    Not (TemporaryLiturgicalFunctionByCanon230p2 c) := by
  intro permit
  rcases permit with h | h
  · have bad := h.2.1
    simp [fn] at bad
  · exact absent (by simpa [fn] using h.2.2.2)
#print axioms worker1_c230p2_other_function_cannot_bypass_classification

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c230p2_same_diocese_operatively_permits_male_and_female
    (c : TemporaryLiturgicalCase) (lay : LayClassificationByCanon207p1 c.role)
    (fn : c.function = .altarServer)
    (action : c.actionInDiocese c.liturgicalAction c.diocese c.role.baptismalPerson.assessedAt)
    (lawful : c.functionPermittedByLaw c.role.baptismalPerson.person c.diocese c.liturgicalAction c.function c.role.baptismalPerson.assessedAt)
    (designation : ActualTemporaryDesignationByCanon230p2 c)
    (prior : c.bishopDecisionAt.tick <= c.role.baptismalPerson.assessedAt.tick)
    (decision : c.role.baptismalPerson.facts.facts.eventOccurred c.bishopDecision c.bishopDecisionAt)
    (bishop : c.diocesanBishopAt c.bishop c.diocese c.bishopDecisionAt)
    (consultation : c.conferenceOpinionHeard c.bishopDecision c.bishop c.diocese c.bishopDecisionAt)
    (male : c.bishopPolicyPermits c.bishopDecision c.bishop c.diocese .male c.liturgicalAction c.role.baptismalPerson.assessedAt)
    (female : c.bishopPolicyPermits c.bishopDecision c.bishop c.diocese .female c.liturgicalAction c.role.baptismalPerson.assessedAt) :
    AltarServicePermissionByAuthenticInterpretation230p2 {c with candidateSex := .male} ∧
    AltarServicePermissionByAuthenticInterpretation230p2 {c with candidateSex := .female} :=
  ⟨⟨lay, fn, action, lawful, designation, prior, decision, bishop, consultation, male⟩,
   ⟨lay, fn, action, lawful, designation, prior, decision, bishop, consultation, female⟩⟩
#print axioms worker1_c230p2_same_diocese_operatively_permits_male_and_female

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p2_other_diocese_permission_not_sufficient
    (c : TemporaryLiturgicalCase) (otherDiocese : CanonLaw.Ontology.InstitutionId)
    (fn : c.function = .altarServer)
    (different : otherDiocese ≠ c.diocese)
    (other : c.bishopPolicyPermits c.bishopDecision c.bishop otherDiocese c.candidateSex c.liturgicalAction c.role.baptismalPerson.assessedAt)
    (absent : Not (c.bishopPolicyPermits c.bishopDecision c.bishop c.diocese c.candidateSex c.liturgicalAction c.role.baptismalPerson.assessedAt)) :
    Not (TemporaryLiturgicalFunctionByCanon230p2 c) := by
  intro permit
  rcases permit with h | h
  · have bad := h.2.1
    simp [fn] at bad
  · have altar : AltarServicePermissionByAuthenticInterpretation230p2 c := by simpa [fn] using h.2.2.2
    exact absent altar.2.2.2.2.2.2.2.2.2
#print axioms worker1_c230p2_other_diocese_permission_not_sufficient

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p2_missing_consultation_or_deputation_or_decision
    (c : TemporaryLiturgicalCase)
    (missing : Not (ActualTemporaryDesignationByCanon230p2 c) ∨
      Not (c.conferenceOpinionHeard c.bishopDecision c.bishop c.diocese c.bishopDecisionAt) ∨
      Not (c.role.baptismalPerson.facts.facts.eventOccurred c.bishopDecision c.bishopDecisionAt)) :
    Not (AltarServicePermissionByAuthenticInterpretation230p2 c) := by
  intro altar
  rcases missing with h | h | h
  · exact h altar.2.2.2.2.1
  · exact h altar.2.2.2.2.2.2.2.2.1
  · exact h altar.2.2.2.2.2.2.1
#print axioms worker1_c230p2_missing_consultation_or_deputation_or_decision

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p2_altar_permission_no_entitlement_or_actual_performance
    (c : TemporaryLiturgicalCase)
    (permit : AltarServicePermissionByAuthenticInterpretation230p2 c)
    (absent : Not (ActualTemporaryLiturgicalFunctionByCanon230p2 c)) :
    AltarServiceEntitlementExcludedByAuthenticInterpretation230p2 c .temporaryDesignationAlone ∧
    Not (AltarServiceEntitlementExcludedByAuthenticInterpretation230p2 c .independentBasis) ∧
    Not (ActualTemporaryLiturgicalFunctionByCanon230p2 c) := by
  refine ⟨.designationAlone permit, ?_, absent⟩
  intro h
  cases h
#print axioms worker1_c230p2_altar_permission_no_entitlement_or_actual_performance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p2_circular_group_support_and_explanation_without_actual_compliance
    (c : TemporaryLiturgicalCase)
    (bishop : c.diocesanBishopAt c.bishop c.diocese c.role.baptismalPerson.assessedAt)
    (decided : c.role.baptismalPerson.facts.facts.eventOccurred c.bishopDecision c.bishopDecisionAt)
    (authority : c.diocesanBishopAt c.bishop c.diocese c.bishopDecisionAt)
    (reasons : c.femaleAltarPermissionForParticularReasons c.bishopDecision c.bishop c.diocese c.bishopDecisionAt)
    (unsupported : Not (c.maleServerGroupsContinuedAndSupported c.diocese c.role.baptismalPerson.assessedAt))
    (unexplained : Not (c.femaleAltarPermissionExplainedToFaithful c.bishopDecision c.bishop c.diocese c.role.baptismalPerson.assessedAt)) :
    MaleServerGroupSupportDutyByCircular230p2 c ∧ FemaleAltarPermissionExplanationDutyByCircular230p2 c ∧
      Not (c.maleServerGroupsContinuedAndSupported c.diocese c.role.baptismalPerson.assessedAt) ∧
      Not (c.femaleAltarPermissionExplainedToFaithful c.bishopDecision c.bishop c.diocese c.role.baptismalPerson.assessedAt) :=
  ⟨bishop, ⟨decided, authority, reasons⟩, unsupported, unexplained⟩
#print axioms worker1_c230p2_circular_group_support_and_explanation_without_actual_compliance


-- CIC:230:p3@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c230p3_supply_permission_without_performance
    (c : LaySupplyCase) (lay : LayClassificationByCanon207p1 c.role)
    (need : c.churchNeedWarrants c.community c.action c.function c.role.baptismalPerson.assessedAt)
    (scarce : c.ministersLacking c.community c.action c.function c.role.baptismalPerson.assessedAt)
    (prescripts : LaySupplyPrescriptsByCanon230p3 c)
    (absent : Not (ActualLaySupplyByCanon230p3 c)) :
    LaySupplyByCanon230p3 c ∧ Not (QualifiedActualLaySupplyByCanon230p3 c) :=
  ⟨⟨lay, need, scarce, prescripts⟩, fun h => absent h.2⟩
#print axioms worker1_c230p3_supply_permission_without_performance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p3_lack_or_need_or_law_absence_blocks_permission
    (c : LaySupplyCase)
    (missing : Not (c.churchNeedWarrants c.community c.action c.function c.role.baptismalPerson.assessedAt) ∨
      Not (c.ministersLacking c.community c.action c.function c.role.baptismalPerson.assessedAt) ∨
      Not (LaySupplyPrescriptsByCanon230p3 c)) : Not (LaySupplyByCanon230p3 c) := by
  intro permit
  rcases missing with h | h | h
  · exact h permit.2.1
  · exact h permit.2.2.1
  · exact h permit.2.2.2
#print axioms worker1_c230p3_lack_or_need_or_law_absence_blocks_permission

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p3_nonreserved_word_and_prayer_prescripts
    (c : LaySupplyCase)
    (wordLaw : c.prescriptsPermit c.role.baptismalPerson.person c.community c.action (.ministryOfWord false) c.role.baptismalPerson.assessedAt)
    (prayerLaw : c.prescriptsPermit c.role.baptismalPerson.person c.community c.action (.presideLiturgicalPrayer false) c.role.baptismalPerson.assessedAt) :
    LaySupplyPrescriptsByCanon230p3 {c with function := .ministryOfWord false} ∧
    LaySupplyPrescriptsByCanon230p3 {c with function := .presideLiturgicalPrayer false} :=
  ⟨⟨wordLaw, rfl⟩, ⟨prayerLaw, rfl⟩⟩
#print axioms worker1_c230p3_nonreserved_word_and_prayer_prescripts

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p3_reserved_homily_and_priestly_prayer_excluded
    (c : LaySupplyCase) :
    Not (LaySupplyByCanon230p3 {c with function := .ministryOfWord true}) ∧
    Not (LaySupplyByCanon230p3 {c with function := .presideLiturgicalPrayer true}) := by
  constructor
  · intro h; have bad : true = false := h.2.2.2.2; cases bad
  · intro h; have bad : true = false := h.2.2.2.2; cases bad
#print axioms worker1_c230p3_reserved_homily_and_priestly_prayer_excluded

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p3_baptism_requires_same_licit_substitute_route
    (c : LaySupplyCase) (fn : c.function = .conferBaptism)
    (law : c.prescriptsPermit c.role.baptismalPerson.person c.community c.action c.function c.role.baptismalPerson.assessedAt) :
    (LaySupplyPrescriptsByCanon230p3 c ↔ c.licitSubstituteBaptismRoute c.role.baptismalPerson.person c.community c.action c.role.baptismalPerson.assessedAt) := by
  unfold LaySupplyPrescriptsByCanon230p3
  rw [fn] at law ⊢
  exact ⟨fun h => h.2, fun h => ⟨law,h⟩⟩
#print axioms worker1_c230p3_baptism_requires_same_licit_substitute_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p3_communion_nonacolyte_deputation_suffices_for_special_prescript
    (c : LaySupplyCase) (fn : c.function = .distributeHolyCommunion)
    (law : c.prescriptsPermit c.role.baptismalPerson.person c.community c.action c.function c.role.baptismalPerson.assessedAt)
    (_nonacolyte : Not (c.institutedAcolyteAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt))
    (deputed : c.holyCommunionDeputation c.role.baptismalPerson.person c.community c.action c.role.baptismalPerson.assessedAt) :
    LaySupplyPrescriptsByCanon230p3 c := by
  unfold LaySupplyPrescriptsByCanon230p3
  rw [fn] at law ⊢
  exact ⟨law, Or.inr deputed⟩
#print axioms worker1_c230p3_communion_nonacolyte_deputation_suffices_for_special_prescript

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p3_communion_other_deputation_not_enough
    (c : LaySupplyCase) (otherAction : CanonLaw.Ontology.EventId)
    (fn : c.function = .distributeHolyCommunion)
    (_other : c.holyCommunionDeputation c.role.baptismalPerson.person c.community otherAction c.role.baptismalPerson.assessedAt)
    (_distinct : otherAction ≠ c.action)
    (nonacolyte : Not (c.institutedAcolyteAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt))
    (notDeputed : Not (c.holyCommunionDeputation c.role.baptismalPerson.person c.community c.action c.role.baptismalPerson.assessedAt)) :
    Not (LaySupplyByCanon230p3 c) := by
  intro h
  have prescripts := h.2.2.2
  unfold LaySupplyPrescriptsByCanon230p3 at prescripts
  rw [fn] at prescripts
  exact prescripts.2.elim nonacolyte notDeputed
#print axioms worker1_c230p3_communion_other_deputation_not_enough

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c230p3_actual_supply_without_legal_permission_not_qualified
    (c : LaySupplyCase) (act : ActualLaySupplyByCanon230p3 c)
    (unpermitted : Not (LaySupplyByCanon230p3 c)) :
    ActualLaySupplyByCanon230p3 c ∧ Not (QualifiedActualLaySupplyByCanon230p3 c) :=
  ⟨act, fun h => unpermitted h.1⟩
#print axioms worker1_c230p3_actual_supply_without_legal_permission_not_qualified


-- CIC:231:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights CanonLaw.Stage4.PeopleOfGod in
theorem worker1_c231p1_both_durations_give_independent_duties
    (c : LayChurchServiceCase) (lay : LayClassificationByCanon207p1 c.role)
    (permanent : c.specialChurchServiceAt c.role.baptismalPerson.person c.churchInstitution c.service c.function .permanent c.role.baptismalPerson.assessedAt)
    (temporary : c.specialChurchServiceAt c.role.baptismalPerson.person c.churchInstitution c.service c.function .temporary c.role.baptismalPerson.assessedAt) :
    (FormationDutyByCanon231p1 {c with duration := .permanent} ∧ ServicePerformanceDutyByCanon231p1 {c with duration := .permanent}) ∧
    (FormationDutyByCanon231p1 {c with duration := .temporary} ∧ ServicePerformanceDutyByCanon231p1 {c with duration := .temporary}) :=
  ⟨⟨⟨lay, permanent⟩, ⟨lay, permanent⟩⟩, ⟨⟨lay, temporary⟩, ⟨lay, temporary⟩⟩⟩
#print axioms worker1_c231p1_both_durations_give_independent_duties

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p1_duties_even_without_acquisition_or_performance
    (c : LayChurchServiceCase) (formation : String) (service : LaySpecialChurchServiceByCanon231p1 c)
    (unacquired : Not (ActualAppropriateFormationAcquisitionByCanon231p1 c formation))
    (unperformed : Not (ActualServicePerformanceByCanon231p1 c)) :
    FormationDutyByCanon231p1 c ∧ ServicePerformanceDutyByCanon231p1 c ∧
    Not (SpecifiedFormationDutyFulfilledByCanon231p1 c formation) ∧ Not (ServicePerformanceDutyFulfilledByCanon231p1 c) :=
  ⟨service, service, fun h => unacquired h.2, fun h => unperformed h.2.1⟩
#print axioms worker1_c231p1_duties_even_without_acquisition_or_performance

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p1_not_special_service_no_duty_route
    (c : LayChurchServiceCase)
    (missing : Not (c.specialChurchServiceAt c.role.baptismalPerson.person c.churchInstitution c.service c.function c.duration c.role.baptismalPerson.assessedAt)) :
    Not (FormationDutyByCanon231p1 c) ∧ Not (ServicePerformanceDutyByCanon231p1 c) :=
  ⟨fun h => missing h.2, fun h => missing h.2⟩
#print axioms worker1_c231p1_not_special_service_no_duty_route

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p1_no_specific_formation_does_not_erase_general_duties
    (c : LayChurchServiceCase) (formation : String) (service : LaySpecialChurchServiceByCanon231p1 c)
    (unknown : Not (c.formationAppropriateAndRequired c.role.baptismalPerson.person c.churchInstitution c.service c.function formation c.role.baptismalPerson.assessedAt)) :
    FormationDutyByCanon231p1 c ∧ ServicePerformanceDutyByCanon231p1 c ∧ Not (FormationAcquisitionDutyByCanon231p1 c formation) :=
  ⟨service, service, fun h => unknown h.2⟩
#print axioms worker1_c231p1_no_specific_formation_does_not_erase_general_duties

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p1_actual_same_required_formation_fulfills_specified_duty
    (c : LayChurchServiceCase) (formation : String)
    (duty : FormationAcquisitionDutyByCanon231p1 c formation)
    (acquired : ActualAppropriateFormationAcquisitionByCanon231p1 c formation) : SpecifiedFormationDutyFulfilledByCanon231p1 c formation :=
  ⟨duty, acquired⟩
#print axioms worker1_c231p1_actual_same_required_formation_fulfills_specified_duty

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p1_different_formation_not_same_target
    (c : LayChurchServiceCase) (formation other : String) (_distinct : formation ≠ other)
    (_differentAcquired : ActualAppropriateFormationAcquisitionByCanon231p1 c other)
    (absent : Not (ActualAppropriateFormationAcquisitionByCanon231p1 c formation)) :
    Not (SpecifiedFormationDutyFulfilledByCanon231p1 c formation) := fun h => absent h.2
#print axioms worker1_c231p1_different_formation_not_same_target

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p1_full_duty_fulfillment_requires_three_same_act_qualities
    (c : LayChurchServiceCase) (service : LaySpecialChurchServiceByCanon231p1 c)
    (performed : ActualServicePerformanceByCanon231p1 c)
    (conscientious : c.conscientiousPerformance c.performanceEvent c.role.baptismalPerson.person c.service c.function c.role.baptismalPerson.assessedAt)
    (earnest : c.earnestPerformance c.performanceEvent c.role.baptismalPerson.person c.service c.function c.role.baptismalPerson.assessedAt)
    (diligent : c.diligentPerformance c.performanceEvent c.role.baptismalPerson.person c.service c.function c.role.baptismalPerson.assessedAt) :
    ServicePerformanceDutyFulfilledByCanon231p1 c := ⟨service, performed, conscientious, earnest, diligent⟩
#print axioms worker1_c231p1_full_duty_fulfillment_requires_three_same_act_qualities

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p1_missing_earnestness_not_full_compliance
    (c : LayChurchServiceCase) (service : LaySpecialChurchServiceByCanon231p1 c)
    (performed : ActualServicePerformanceByCanon231p1 c)
    (_conscientious : c.conscientiousPerformance c.performanceEvent c.role.baptismalPerson.person c.service c.function c.role.baptismalPerson.assessedAt)
    (_diligent : c.diligentPerformance c.performanceEvent c.role.baptismalPerson.person c.service c.function c.role.baptismalPerson.assessedAt)
    (missing : Not (c.earnestPerformance c.performanceEvent c.role.baptismalPerson.person c.service c.function c.role.baptismalPerson.assessedAt)) :
    ServicePerformanceDutyByCanon231p1 c ∧ ActualServicePerformanceByCanon231p1 c ∧ Not (ServicePerformanceDutyFulfilledByCanon231p1 c) :=
  ⟨service, performed, fun h => missing h.2.2.2.1⟩
#print axioms worker1_c231p1_missing_earnestness_not_full_compliance


-- CIC:231:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p2_service_right_survives_nonpayment_and_civil_defect
    (c : LayServiceRemunerationCase) (service : LaySpecialChurchServiceByCanon231p1 c.service)
    (basis : c.basis = .specialChurchService)
    (nonpayment : Not (ActualRemunerationPaymentByCanon231p2 c))
    (civilDefect : Not (c.remunerationPrescriptsOfCivilLawObserved c.service.role.baptismalPerson.person c.service.churchInstitution c.service.service c.arrangement c.amount c.currency c.service.role.baptismalPerson.assessedAt)) :
    RemunerationByCanon231p2 c ∧ Not (RemunerationRightFulfilledByCanon231p2 c) ∧ Not (AdequateLawfulRemunerationByCanon231p2 c) :=
  ⟨⟨service,basis⟩, fun h => nonpayment h.2.2, fun h => civilDefect h.2.2.2⟩
#print axioms worker1_c231p2_service_right_survives_nonpayment_and_civil_defect

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p2_conferral_alone_does_not_defeat_independent_same_service_right
    (c : LayServiceRemunerationCase) (stable : StableLayMinistryCase)
    (_same : stable.role = c.service.role)
    (_conferral : QualifiedStableMinistryConferralBySpiritusDomini2021 stable)
    (service : LaySpecialChurchServiceByCanon231p1 c.service) :
    RemunerationByCanon231p2 {c with basis := .specialChurchService} ∧
    Not (RemunerationByCanon231p2 {c with basis := .stableMinistryConferralAlone}) := by
  refine ⟨⟨service,rfl⟩, ?_⟩
  intro h
  have bad : LayServiceRemunerationBasis.stableMinistryConferralAlone = .specialChurchService := h.2
  cases bad
#print axioms worker1_c231p2_conferral_alone_does_not_defeat_independent_same_service_right

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p2_no_special_service_no_direct_remuneration_or_benefit_right
    (c : LayServiceRemunerationCase) (missing : Not (LaySpecialChurchServiceByCanon231p1 c.service)) :
    Not (RemunerationByCanon231p2 c) ∧ ∀ kind, Not (LayServiceBenefitRightByCanon231p2 c kind) :=
  ⟨fun h => missing h.1, fun _ h => missing h⟩
#print axioms worker1_c231p2_no_special_service_no_direct_remuneration_or_benefit_right

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p2_adequate_lawful_actual_payment_fulfills_right
    (c : LayServiceRemunerationCase) (right : RemunerationByCanon231p2 c)
    (adequate : AdequateLawfulRemunerationByCanon231p2 c)
    (paid : ActualRemunerationPaymentByCanon231p2 c) : RemunerationRightFulfilledByCanon231p2 c :=
  ⟨right,adequate,paid⟩
#print axioms worker1_c231p2_adequate_lawful_actual_payment_fulfills_right

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p2_paid_without_family_needs_or_civil_compliance_not_fulfilled
    (c : LayServiceRemunerationCase) (paid : ActualRemunerationPaymentByCanon231p2 c)
    (defect : Not (c.providesDecentlyForFamilyNeedsAsApplicable c.service.role.baptismalPerson.person c.service.service c.arrangement c.amount c.currency c.service.role.baptismalPerson.assessedAt) ∨
      Not (c.remunerationPrescriptsOfCivilLawObserved c.service.role.baptismalPerson.person c.service.churchInstitution c.service.service c.arrangement c.amount c.currency c.service.role.baptismalPerson.assessedAt)) :
    ActualRemunerationPaymentByCanon231p2 c ∧ Not (RemunerationRightFulfilledByCanon231p2 c) := by
  refine ⟨paid, ?_⟩
  intro fulfilled
  rcases defect with h | h
  · exact h fulfilled.2.1.2.2.1
  · exact h fulfilled.2.1.2.2.2
#print axioms worker1_c231p2_paid_without_family_needs_or_civil_compliance_not_fulfilled

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p2_different_amount_does_not_pay_this_amount
    (c : LayServiceRemunerationCase) (other : Nat) (_distinct : other ≠ c.amount)
    (_otherPaid : ActualRemunerationPaymentByCanon231p2 {c with amount := other})
    (missing : Not (ActualRemunerationPaymentByCanon231p2 c)) : Not (RemunerationRightFulfilledByCanon231p2 c) :=
  fun h => missing h.2.2
#print axioms worker1_c231p2_different_amount_does_not_pay_this_amount

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p2_three_independent_benefit_rights_without_actual_provision
    (c : LayServiceRemunerationCase) (service : LaySpecialChurchServiceByCanon231p1 c.service)
    (absent : ∀ kind, Not (ActualDueBenefitProvisionByCanon231p2 c kind)) :
    LayServiceBenefitRightByCanon231p2 c .socialProvision ∧ LayServiceBenefitRightByCanon231p2 c .socialSecurity ∧
    LayServiceBenefitRightByCanon231p2 c .healthAssistance ∧ ∀ kind, Not (BenefitRightFulfilledByCanon231p2 c kind) :=
  ⟨service,service,service,fun kind h => absent kind h.2⟩
#print axioms worker1_c231p2_three_independent_benefit_rights_without_actual_provision

open CanonLaw.Stage4.FaithfulRights in
theorem worker1_c231p2_one_duly_provided_benefit_not_the_other_two
    (c : LayServiceRemunerationCase) (service : LaySpecialChurchServiceByCanon231p1 c.service)
    (provision : ActualDueBenefitProvisionByCanon231p2 c .socialProvision)
    (missingSecurity : Not (ActualDueBenefitProvisionByCanon231p2 c .socialSecurity))
    (missingHealth : Not (ActualDueBenefitProvisionByCanon231p2 c .healthAssistance)) :
    BenefitRightFulfilledByCanon231p2 c .socialProvision ∧ Not (BenefitRightFulfilledByCanon231p2 c .socialSecurity) ∧ Not (BenefitRightFulfilledByCanon231p2 c .healthAssistance) :=
  ⟨⟨service,provision⟩,fun h => missingSecurity h.2,fun h => missingHealth h.2⟩
#print axioms worker1_c231p2_one_duly_provided_benefit_not_the_other_two


-- CIC:232:main@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c232_church_has_duty_right_and_exclusivity_without_formation
    (c : SacredMinisterFormationRight) (subject : SacredFormationSubjectByCanon232 c)
    (absent : Not (ActualSacredMinistryFormationByCanon232 c)) :
    FormationDutyByCanon232 c ∧ FormationRightByCanon232 c ∧
    FormationAuthorityExcludedByCanon232 c .independentSacredFormationClaim ∧
    Not (QualifiedActualSacredMinistryFormationByCanon232 c) :=
  ⟨subject, subject, .independentSacredFormationClaim subject, fun h => absent h.2⟩
#print axioms worker1_c232_church_has_duty_right_and_exclusivity_without_formation

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c232_nonchurch_entity_or_missing_designation_blocks_direct_route
    (c : SacredMinisterFormationRight)
    (missing : Not (c.isChurchAt c.church c.assessedAt) ∨ Not (c.designatedForSacredMinistryAt c.candidate c.church c.sacredMinistry c.assessedAt)) :
    Not (FormationDutyByCanon232 c) ∧ Not (FormationRightByCanon232 c) := by
  have noSubject : Not (SacredFormationSubjectByCanon232 c) := fun h => missing.elim (fun no => no h.1) (fun no => no h.2)
  exact ⟨noSubject,noSubject⟩
#print axioms worker1_c232_nonchurch_entity_or_missing_designation_blocks_direct_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c232_exclusivity_does_not_exclude_ecclesial_authorization
    (c : SacredMinisterFormationRight) (subject : SacredFormationSubjectByCanon232 c)
    (mandate : c.authorizedFormationProviderAt c.provider c.church c.candidate c.sacredMinistry c.assessedAt) :
    QualifiedFormationProviderByCanon232 c ∧ FormationAuthorityExcludedByCanon232 c .independentSacredFormationClaim ∧
    Not (FormationAuthorityExcludedByCanon232 c .ecclesialAuthorization) := by
  refine ⟨⟨subject,mandate⟩,.independentSacredFormationClaim subject,?_⟩
  intro h; cases h
#print axioms worker1_c232_exclusivity_does_not_exclude_ecclesial_authorization

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c232_same_authorized_actual_formation_qualified
    (c : SacredMinisterFormationRight) (provider : QualifiedFormationProviderByCanon232 c)
    (actual : ActualSacredMinistryFormationByCanon232 c) : QualifiedActualSacredMinistryFormationByCanon232 c :=
  ⟨provider,actual⟩
#print axioms worker1_c232_same_authorized_actual_formation_qualified

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c232_other_candidate_authority_cannot_qualify_this_formation
    (c : SacredMinisterFormationRight) (other : CanonLaw.Ontology.PhysicalPersonId)
    (_distinct : c.candidate ≠ other)
    (_otherMandate : c.authorizedFormationProviderAt c.provider c.church other c.sacredMinistry c.assessedAt)
    (missing : Not (c.authorizedFormationProviderAt c.provider c.church c.candidate c.sacredMinistry c.assessedAt))
    (actual : ActualSacredMinistryFormationByCanon232 c) :
    ActualSacredMinistryFormationByCanon232 c ∧ Not (QualifiedActualSacredMinistryFormationByCanon232 c) :=
  ⟨actual, fun h => missing h.1.2⟩
#print axioms worker1_c232_other_candidate_authority_cannot_qualify_this_formation


-- CIC:233:p1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p1_source_emphasis_all_six_subjects
    (community family : CanonLaw.Ontology.InstitutionId) (person : CanonLaw.Ontology.PhysicalPersonId) :
    VocationDutyEmphasisByCanon233p1 (.wholeChristianCommunity community) = .wholeCommunity ∧
    VocationDutyEmphasisByCanon233p1 (.christianFamily family) = .especially ∧
    VocationDutyEmphasisByCanon233p1 (.educator person) = .especially ∧
    VocationDutyEmphasisByCanon233p1 (.priest person) = .particularManner ∧
    VocationDutyEmphasisByCanon233p1 (.pastor person) = .especiallyPastors ∧
    VocationDutyEmphasisByCanon233p1 (.diocesanBishop person) = .foremostBishops :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
#print axioms worker1_c233p1_source_emphasis_all_six_subjects

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p1_all_qualified_subjects_foster_vocations
    (c : VocationPromotionCase) (family : CanonLaw.Ontology.InstitutionId) (person : CanonLaw.Ontology.PhysicalPersonId)
    (community : c.subjectRoleAt (.wholeChristianCommunity c.community) c.community c.diocese c.church c.assessedAt)
    (familyRole : c.subjectRoleAt (.christianFamily family) c.community c.diocese c.church c.assessedAt)
    (educator : c.subjectRoleAt (.educator person) c.community c.diocese c.church c.assessedAt)
    (priest : c.subjectRoleAt (.priest person) c.community c.diocese c.church c.assessedAt)
    (pastor : c.subjectRoleAt (.pastor person) c.community c.diocese c.church c.assessedAt)
    (bishop : c.subjectRoleAt (.diocesanBishop person) c.community c.diocese c.church c.assessedAt) :
    CommunityVocationDutyByCanon233p1 {c with subject := .wholeChristianCommunity c.community} ∧
    CommunityVocationDutyByCanon233p1 {c with subject := .christianFamily family} ∧
    CommunityVocationDutyByCanon233p1 {c with subject := .educator person} ∧
    CommunityVocationDutyByCanon233p1 {c with subject := .priest person} ∧
    CommunityVocationDutyByCanon233p1 {c with subject := .pastor person} ∧
    CommunityVocationDutyByCanon233p1 {c with subject := .diocesanBishop person} :=
  ⟨community,familyRole,educator,priest,pastor,bishop⟩
#print axioms worker1_c233p1_all_qualified_subjects_foster_vocations

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p1_duty_not_automatic_actual_promotion_or_result
    (c : VocationPromotionCase) (duty : CommunityVocationDutyByCanon233p1 c)
    (unperformed : Not (ActualVocationPromotionByCanon233p1 c))
    (insufficient : Not (c.sufficientMinistryProvidedForUniversalChurch c.church c.assessedAt)) :
    CommunityVocationDutyByCanon233p1 c ∧ Not (ActualVocationPromotionByCanon233p1 c) ∧
    Not (c.sufficientMinistryProvidedForUniversalChurch c.church c.assessedAt) :=
  ⟨duty,unperformed,insufficient⟩
#print axioms worker1_c233p1_duty_not_automatic_actual_promotion_or_result

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p1_educator_duty_not_diocesan_bishop_duty
    (c : VocationPromotionCase) (educator bishop : CanonLaw.Ontology.PhysicalPersonId)
    (role : c.subject = .educator educator) (duty : CommunityVocationDutyByCanon233p1 c) :
    CommunityVocationDutyByCanon233p1 c ∧ Not (BishopVocationCareDutyByCanon233p1 c bishop) := by
  refine ⟨duty,?_⟩
  intro h
  have impossible : VocationDutySubject.educator educator = .diocesanBishop bishop := role.symm.trans h.2
  cases impossible
#print axioms worker1_c233p1_educator_duty_not_diocesan_bishop_duty

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p1_bishop_teaching_and_initiative_duties_without_performance
    (c : VocationPromotionCase) (bishop : CanonLaw.Ontology.PhysicalPersonId)
    (care : BishopVocationCareDutyByCanon233p1 c bishop)
    (entrusted : c.entrustedPeopleAt bishop c.diocese c.community c.assessedAt)
    (noTeaching : Not (ActualBishopVocationTeachingByCanon233p1 c bishop))
    (noEncourage : Not (ActualBishopEncouragementByCanon233p1 c bishop))
    (noSupport : Not (ActualBishopSupportByCanon233p1 c bishop)) :
    BishopVocationTeachingDutyByCanon233p1 c bishop ∧ BishopVocationInitiativeDutyByCanon233p1 c bishop ∧
    Not (ActualBishopVocationTeachingByCanon233p1 c bishop) ∧ Not (ActualBishopEncouragementByCanon233p1 c bishop) ∧
    Not (ActualBishopSupportByCanon233p1 c bishop) :=
  ⟨⟨care,entrusted⟩,care,noTeaching,noEncourage,noSupport⟩
#print axioms worker1_c233p1_bishop_teaching_and_initiative_duties_without_performance

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p1_different_entrusted_community_not_same_teaching_route
    (c : VocationPromotionCase) (bishop : CanonLaw.Ontology.PhysicalPersonId) (other : CanonLaw.Ontology.InstitutionId)
    (care : BishopVocationCareDutyByCanon233p1 c bishop)
    (_other : c.entrustedPeopleAt bishop c.diocese other c.assessedAt)
    (_different : other ≠ c.community)
    (missing : Not (c.entrustedPeopleAt bishop c.diocese c.community c.assessedAt)) :
    BishopVocationCareDutyByCanon233p1 c bishop ∧ Not (BishopVocationTeachingDutyByCanon233p1 c bishop) :=
  ⟨care,fun h => missing h.2⟩
#print axioms worker1_c233p1_different_entrusted_community_not_same_teaching_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p1_teaching_one_topic_incomplete
    (c : VocationPromotionCase) (bishop : CanonLaw.Ontology.PhysicalPersonId)
    (_taught : c.taughtImportanceOfSacredMinistry c.teachingAct bishop c.community c.assessedAt)
    (missing : Not (c.taughtNeedOfMinisters c.teachingAct bishop c.community c.church c.assessedAt)) :
    Not (ActualBishopVocationTeachingByCanon233p1 c bishop) := fun h => missing h.2.2
#print axioms worker1_c233p1_teaching_one_topic_incomplete

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p1_ordinary_initiative_and_instituted_project
    (c : VocationPromotionCase) (bishop : CanonLaw.Ontology.PhysicalPersonId)
    (duty : BishopVocationInitiativeDutyByCanon233p1 c bishop)
    (initiative : c.initiativeFostersVocations c.initiative c.diocese c.assessedAt) :
    IdentifiedVocationInitiativeDutyByCanon233p1 c bishop ∧
    (EspeciallyInstitutedVocationProjectByCanon233p1 c bishop ↔ c.institutedProjectForVocations c.initiative c.diocese c.assessedAt) :=
  ⟨⟨duty,initiative⟩,⟨fun h => h.2,fun h => ⟨⟨duty,initiative⟩,h⟩⟩⟩
#print axioms worker1_c233p1_ordinary_initiative_and_instituted_project

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p1_encouragement_not_support
    (c : VocationPromotionCase) (bishop : CanonLaw.Ontology.PhysicalPersonId)
    (encouraged : ActualBishopEncouragementByCanon233p1 c bishop)
    (unsupported : Not (ActualBishopSupportByCanon233p1 c bishop)) :
    ActualBishopEncouragementByCanon233p1 c bishop ∧ Not (ActualBishopSupportByCanon233p1 c bishop) :=
  ⟨encouraged,unsupported⟩
#print axioms worker1_c233p1_encouragement_not_support


-- CIC:233:p2@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p2_priest_and_bishop_duties_same_self_called_candidate
    (c : MatureVocationCareCase)
    (priest : c.caregiverRoleAt c.caregiver .priest c.community c.assessedAt)
    (bishop : c.caregiverRoleAt c.caregiver .diocesanBishop c.community c.assessedAt)
    (man : c.candidateIsManAt c.candidate c.assessedAt)
    (mature : c.candidateOfMoreMatureAgeAt c.candidate c.assessedAt)
    (call : c.considersSelfCalledAt c.candidate c.sacredMinistry c.assessedAt) :
    MatureCandidateCareByCanon233p2 {c with caregiverRole := .priest} ∧
    SpecialBishopMatureCandidateCareByCanon233p2 {c with caregiverRole := .diocesanBishop} :=
  ⟨⟨priest,man,mature,call⟩,⟨⟨bishop,man,mature,call⟩,rfl⟩⟩
#print axioms worker1_c233p2_priest_and_bishop_duties_same_self_called_candidate

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p2_priest_ordinary_care_not_bishop_emphasis
    (c : MatureVocationCareCase) (role : c.caregiverRole = .priest)
    (duty : MatureCandidateCareByCanon233p2 c) :
    MatureCandidateCareByCanon233p2 c ∧ Not (SpecialBishopMatureCandidateCareByCanon233p2 c) := by
  refine ⟨duty,?_⟩
  intro h
  have bad : MatureVocationCareRole.priest = .diocesanBishop := role.symm.trans h.2
  cases bad
#print axioms worker1_c233p2_priest_ordinary_care_not_bishop_emphasis

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p2_missing_mature_man_or_self_call_blocks_specific_route
    (c : MatureVocationCareCase)
    (missing : Not (c.candidateIsManAt c.candidate c.assessedAt) ∨
        Not (c.candidateOfMoreMatureAgeAt c.candidate c.assessedAt) ∨
        Not (c.considersSelfCalledAt c.candidate c.sacredMinistry c.assessedAt)) :
    Not (MatureCandidateCareByCanon233p2 c) := by
  intro h
  rcases missing with hn | hn | hn
  · exact hn h.2.1
  · exact hn h.2.2.1
  · exact hn h.2.2.2
#print axioms worker1_c233p2_missing_mature_man_or_self_call_blocks_specific_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p2_duty_without_actual_word_deed_preparation
    (c : MatureVocationCareCase) (duty : MatureCandidateCareByCanon233p2 c)
    (noWord : Not (ActualPrudentWordAssistanceByCanon233p2 c))
    (noDeed : Not (ActualPrudentDeedAssistanceByCanon233p2 c))
    (noPreparation : Not (ActualDueCandidatePreparationByCanon233p2 c)) :
    MatureCandidateCareByCanon233p2 c ∧ Not (ActualPrudentWordAssistanceByCanon233p2 c) ∧
    Not (ActualPrudentDeedAssistanceByCanon233p2 c) ∧ Not (ActualDueCandidatePreparationByCanon233p2 c) :=
  ⟨duty,noWord,noDeed,noPreparation⟩
#print axioms worker1_c233p2_duty_without_actual_word_deed_preparation

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p2_word_deed_and_preparation_together
    (c : MatureVocationCareCase) (duty : MatureCandidateCareByCanon233p2 c)
    (word : ActualPrudentWordAssistanceByCanon233p2 c)
    (deed : ActualPrudentDeedAssistanceByCanon233p2 c)
    (preparation : ActualDueCandidatePreparationByCanon233p2 c) : MatureCandidateCareFulfilledByCanon233p2 c :=
  ⟨duty,word,deed,preparation⟩
#print axioms worker1_c233p2_word_deed_and_preparation_together

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c233p2_word_without_same_candidate_deed_not_fulfilled
    (c : MatureVocationCareCase) (other : CanonLaw.Ontology.PhysicalPersonId)
    (_different : other ≠ c.candidate)
    (_word : ActualPrudentWordAssistanceByCanon233p2 c)
    (_otherDeed : c.prudentlyAssistedInDeed c.deedAssistanceEvent c.caregiver other c.community c.sacredMinistry c.assessedAt)
    (absent : Not (c.prudentlyAssistedInDeed c.deedAssistanceEvent c.caregiver c.candidate c.community c.sacredMinistry c.assessedAt)) :
    Not (MatureCandidateCareFulfilledByCanon233p2 c) := fun h => absent h.2.2.1.2
#print axioms worker1_c233p2_word_without_same_candidate_deed_not_fulfilled


-- CIC:234:p1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p1_both_existing_institution_kinds_have_duties
    (c : MinorSeminaryInstitutionCase)
    (minor : c.classificationAt c.institution .minorSeminary c.diocese c.assessedAt)
    (similar : c.classificationAt c.institution .similarInstitution c.diocese c.assessedAt)
    (existsNow : c.institutionExistsAt c.institution c.diocese c.assessedAt) :
    (MinorSeminaryPreservationDutyByCanon234p1 {c with kind := .minorSeminary} ∧
      MinorSeminaryFosteringDutyByCanon234p1 {c with kind := .minorSeminary} ∧
      MinorSeminaryFormationProvisionDutyByCanon234p1 {c with kind := .minorSeminary}) ∧
    (MinorSeminaryPreservationDutyByCanon234p1 {c with kind := .similarInstitution} ∧
      MinorSeminaryFosteringDutyByCanon234p1 {c with kind := .similarInstitution} ∧
      MinorSeminaryFormationProvisionDutyByCanon234p1 {c with kind := .similarInstitution}) :=
  ⟨⟨⟨minor,existsNow⟩,⟨minor,existsNow⟩,⟨minor,existsNow⟩⟩,
    ⟨⟨similar,existsNow⟩,⟨similar,existsNow⟩,⟨similar,existsNow⟩⟩⟩
#print axioms worker1_c234p1_both_existing_institution_kinds_have_duties

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p1_duties_without_actual_preservation_fostering_formation
    (c : MinorSeminaryInstitutionCase) (existsNow : ExistingMinorSeminaryByCanon234p1 c)
    (notPreserved : Not (ActualMinorSeminaryPreservationByCanon234p1 c))
    (notFostered : Not (ActualMinorSeminaryFosteringByCanon234p1 c))
    (noFormation : Not (ActualMinorSeminaryFormationByCanon234p1 c)) :
    MinorSeminaryPreservationDutyByCanon234p1 c ∧ MinorSeminaryFosteringDutyByCanon234p1 c ∧
    MinorSeminaryFormationProvisionDutyByCanon234p1 c ∧ Not (ActualMinorSeminaryPreservationByCanon234p1 c) ∧
    Not (ActualMinorSeminaryFosteringByCanon234p1 c) ∧ Not (ActualMinorSeminaryFormationByCanon234p1 c) :=
  ⟨existsNow,existsNow,existsNow,notPreserved,notFostered,noFormation⟩
#print axioms worker1_c234p1_duties_without_actual_preservation_fostering_formation

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p1_formation_three_subjects_and_vocation_purpose_same_program
    (c : MinorSeminaryInstitutionCase)
    (religious : c.specialReligiousFormation c.institution c.diocese c.educationalProgram c.assessedAt)
    (humanities : c.humanisticInstruction c.institution c.diocese c.educationalProgram c.assessedAt)
    (science : c.scientificInstruction c.institution c.diocese c.educationalProgram c.assessedAt)
    (purpose : c.programForFosteringVocations c.institution c.diocese c.educationalProgram c.assessedAt) :
    ActualMinorSeminaryFormationByCanon234p1 c := ⟨religious,humanities,science,purpose⟩
#print axioms worker1_c234p1_formation_three_subjects_and_vocation_purpose_same_program

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p1_other_program_science_not_same_program_formation
    (c : MinorSeminaryInstitutionCase) (other : String) (_distinct : other ≠ c.educationalProgram)
    (_otherScience : c.scientificInstruction c.institution c.diocese other c.assessedAt)
    (missing : Not (c.scientificInstruction c.institution c.diocese c.educationalProgram c.assessedAt)) :
    Not (ActualMinorSeminaryFormationByCanon234p1 c) := fun h => missing h.2.2.1
#print axioms worker1_c234p1_other_program_science_not_same_program_formation

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p1_prospective_erection_duty_without_existing_institution_or_action
    (c : MinorSeminaryInstitutionCase) (judgment : ExpedientErectionJudgmentByCanon234p1 c)
    (bishop : c.diocesanBishopAt c.bishop c.diocese c.assessedAt)
    (notExisting : Not (c.institutionExistsAt c.institution c.diocese c.assessedAt))
    (noProvision : Not (ActualProvisionForErectionByCanon234p1 c))
    (noErection : Not (ActualInstitutionErectionByCanon234p1 c)) :
    ErectionByCanon234p1 c ∧ Not (MinorSeminaryPreservationDutyByCanon234p1 c) ∧
    Not (ActualProvisionForErectionByCanon234p1 c) ∧ Not (ActualInstitutionErectionByCanon234p1 c) :=
  ⟨⟨judgment,bishop⟩,fun h => notExisting h.2,noProvision,noErection⟩
#print axioms worker1_c234p1_prospective_erection_duty_without_existing_institution_or_action

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p1_wrong_or_nonoperative_or_unqualified_judgment_blocks_duty
    (c : MinorSeminaryInstitutionCase)
    (missing : Not (c.judgedExpedientToErect c.judgment c.bishop c.diocese c.institution c.kind c.judgmentAt) ∨
      Not (c.judgmentOperativeAt c.judgment c.bishop c.diocese c.institution c.assessedAt) ∨
      Not (c.diocesanBishopAt c.bishop c.diocese c.assessedAt)) :
    Not (ErectionByCanon234p1 c) := by
  intro h
  rcases missing with no | no | no
  · exact no h.1.2.2.2.2.1
  · exact no h.1.2.2.2.2.2
  · exact no h.2
#print axioms worker1_c234p1_wrong_or_nonoperative_or_unqualified_judgment_blocks_duty

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p1_bishop_provides_for_erection_before_actual_erection
    (c : MinorSeminaryInstitutionCase) (duty : ErectionByCanon234p1 c)
    (provision : ActualProvisionForErectionByCanon234p1 c)
    (noErection : Not (ActualInstitutionErectionByCanon234p1 c)) :
    ErectionByCanon234p1 c ∧ ActualProvisionForErectionByCanon234p1 c ∧ Not (ActualInstitutionErectionByCanon234p1 c) :=
  ⟨duty,provision,noErection⟩
#print axioms worker1_c234p1_bishop_provides_for_erection_before_actual_erection


-- CIC:234:p2@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p2_default_reviewed_duty_with_regional_curriculum_without_actual_delivery
    (c : PriesthoodPreparatoryStudiesCase) (subject : PreparatoryStudiesSubjectByCanon234p2 c)
    (reviewed : c.exceptionReviewComplete c.candidate c.region c.assessedAt)
    (nonexceptional : Not (ParticularStudiesExceptionByCanon234p2 c))
    (curriculum : c.preparesRegionalYouthForHigherStudies c.region c.curriculum c.assessedAt)
    (absent : Not (ActualPreparatoryStudiesByCanon234p2 c)) :
    PreparatoryStudiesByCanon234p2 c ∧ Not (PreparatoryStudiesDutyFulfilledByCanon234p2 c) :=
  ⟨⟨⟨subject,reviewed,nonexceptional⟩,curriculum⟩,fun h => absent h.2⟩
#print axioms worker1_c234p2_default_reviewed_duty_with_regional_curriculum_without_actual_delivery

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p2_same_case_exception_blocks_only_ordinary_route
    (c : PriesthoodPreparatoryStudiesCase) (subject : PreparatoryStudiesSubjectByCanon234p2 c)
    (circumstance : c.particularCircumstancesSuggestOtherwise c.candidate c.region c.assessedAt)
    (actual : ActualPreparatoryStudiesByCanon234p2 c) :
    ParticularStudiesExceptionByCanon234p2 c ∧ Not (PreparatoryStudiesByCanon234p2 c) ∧
    ActualPreparatoryStudiesByCanon234p2 c :=
  ⟨⟨subject,circumstance⟩,exception_does_not_trigger_universal_local_curriculum_rule c ⟨subject,circumstance⟩,actual⟩
#print axioms worker1_c234p2_same_case_exception_blocks_only_ordinary_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p2_unsurveyed_case_establishes_neither_route
    (c : PriesthoodPreparatoryStudiesCase)
    (unreviewed : Not (c.exceptionReviewComplete c.candidate c.region c.assessedAt))
    (noCircumstance : Not (c.particularCircumstancesSuggestOtherwise c.candidate c.region c.assessedAt)) :
    Not (OrdinaryPreparatoryStudiesDutyByCanon234p2 c) ∧ Not (ParticularStudiesExceptionByCanon234p2 c) :=
  ⟨fun h => unreviewed h.2.1,fun h => noCircumstance h.2⟩
#print axioms worker1_c234p2_unsurveyed_case_establishes_neither_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p2_other_region_curriculum_does_not_establish_local_standard
    (c : PriesthoodPreparatoryStudiesCase) (other : CanonLaw.Ontology.TerritoryId)
    (_different : other ≠ c.region)
    (_otherCurriculum : c.preparesRegionalYouthForHigherStudies other c.curriculum c.assessedAt)
    (missing : Not (c.preparesRegionalYouthForHigherStudies c.region c.curriculum c.assessedAt))
    (duty : OrdinaryPreparatoryStudiesDutyByCanon234p2 c) :
    OrdinaryPreparatoryStudiesDutyByCanon234p2 c ∧ Not (PreparatoryStudiesByCanon234p2 c) :=
  ⟨duty,fun h => missing h.2⟩
#print axioms worker1_c234p2_other_region_curriculum_does_not_establish_local_standard

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p2_youth_or_priesthood_intention_or_own_region_missing
    (c : PriesthoodPreparatoryStudiesCase)
    (missing : Not (c.youthAt c.candidate c.assessedAt) ∨ Not (c.intendsPriesthoodAt c.candidate c.assessedAt) ∨
      Not (c.ownRegionAt c.candidate c.region c.assessedAt)) :
    Not (PreparatoryStudiesSubjectByCanon234p2 c) := by
  intro h
  rcases missing with no | no | no
  · exact no h.1
  · exact no h.2.1
  · exact no h.2.2
#print axioms worker1_c234p2_youth_or_priesthood_intention_or_own_region_missing

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p2_distinct_instruction_events_can_fulfill_same_curriculum
    (c : PriesthoodPreparatoryStudiesCase) (duty : PreparatoryStudiesByCanon234p2 c)
    (_distinct : c.humanisticInstructionEvent ≠ c.scientificInstructionEvent)
    (humanTime : c.humanisticInstructionAt.tick <= c.assessedAt.tick)
    (humanEvent : c.facts.facts.eventOccurred c.humanisticInstructionEvent c.humanisticInstructionAt)
    (human : c.receivedHumanisticFormation c.humanisticInstructionEvent c.candidate c.region c.curriculum c.humanisticInstructionAt)
    (scienceTime : c.scientificInstructionAt.tick <= c.assessedAt.tick)
    (scienceEvent : c.facts.facts.eventOccurred c.scientificInstructionEvent c.scientificInstructionAt)
    (science : c.receivedScientificFormation c.scientificInstructionEvent c.candidate c.region c.curriculum c.scientificInstructionAt) :
    PreparatoryStudiesDutyFulfilledByCanon234p2 c :=
  ⟨duty,⟨humanTime,humanEvent,human,scienceTime,scienceEvent,science⟩⟩
#print axioms worker1_c234p2_distinct_instruction_events_can_fulfill_same_curriculum

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c234p2_other_candidate_science_cannot_fulfill_this_curriculum
    (c : PriesthoodPreparatoryStudiesCase) (other : CanonLaw.Ontology.PhysicalPersonId)
    (_different : other ≠ c.candidate)
    (_otherScience : c.receivedScientificFormation c.scientificInstructionEvent other c.region c.curriculum c.scientificInstructionAt)
    (missing : Not (c.receivedScientificFormation c.scientificInstructionEvent c.candidate c.region c.curriculum c.scientificInstructionAt)) :
    Not (PreparatoryStudiesDutyFulfilledByCanon234p2 c) := fun h => missing h.2.2.2.2.2.2
#print axioms worker1_c234p2_other_candidate_science_cannot_fulfill_this_curriculum


-- CIC:235:p1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p1_duty_without_actual_course_and_lowering_judgment
    (c : MajorSeminaryTrainingCase) (youth : c.youthAt c.candidate c.assessedAt)
    (intent : c.intendsPriesthoodAt c.candidate c.assessedAt)
    (absent : Not (MajorSeminaryDurationByCanon235p1 c)) :
    MajorSeminaryFormationDutyByCanon235p1 c ∧ Not (MajorSeminaryFormationDutyFulfilledByCanon235p1 c) :=
  ⟨⟨youth,intent⟩,fun h => absent h.2.1⟩
#print axioms worker1_c235p1_duty_without_actual_course_and_lowering_judgment

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p1_whole_course_without_exceptional_judgment
    (c : MajorSeminaryTrainingCase) (whole : WholeCourseMajorSeminaryFormationByCanon235p1 c)
    (noJudgment : Not (BishopShorterFormationJudgmentByCanon235p1 c)) :
    MajorSeminaryDurationByCanon235p1 c ∧ Not (ShorterMajorSeminaryFormationByCanon235p1 c) :=
  ⟨Or.inl whole,fun h => noJudgment h.2.1⟩
#print axioms worker1_c235p1_whole_course_without_exceptional_judgment

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p1_actual_coverage_gap_blocks_whole_course
    (c : MajorSeminaryTrainingCase) (time : CanonLaw.Ontology.Instant)
    (begin : c.formationTime.start.tick <= time.tick) (finish : time.tick <= c.formationTime.finish.tick)
    (gap : Not (∃ period, period ∈ c.trainingPeriods ∧
      period.period.start.tick <= time.tick ∧ time.tick <= period.period.finish.tick)) :
    Not (WholeCourseMajorSeminaryFormationByCanon235p1 c) := fun h => gap (h.2 time begin finish)
#print axioms worker1_c235p1_actual_coverage_gap_blocks_whole_course

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p1_exact_four_distinct_verified_years_shorter_route
    (c : MajorSeminaryTrainingCase) (periods : QualifiedMajorSeminaryTrainingPeriodsByCanon235p1 c)
    (judgment : BishopShorterFormationJudgmentByCanon235p1 c)
    (counted : c.verifiedDistinctSeminaryYears c.candidate c.formationCourse c.formationTime c.trainingPeriods c.completedDistinctSeminaryYears)
    (years : c.completedDistinctSeminaryYears = 4) : ShorterMajorSeminaryFormationByCanon235p1 c :=
  ⟨periods,judgment,counted,by rw [years]; exact Nat.le_refl 4⟩
#print axioms worker1_c235p1_exact_four_distinct_verified_years_shorter_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p1_even_approved_three_years_do_not_qualify
    (c : MajorSeminaryTrainingCase) (_approved : BishopShorterFormationJudgmentByCanon235p1 c)
    (years : c.completedDistinctSeminaryYears = 3) : Not (ShorterMajorSeminaryFormationByCanon235p1 c) := by
  intro h
  have impossible := h.2.2.2
  rw [years] at impossible
  omega
#print axioms worker1_c235p1_even_approved_three_years_do_not_qualify

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p1_no_actual_competent_operative_judgment_no_exception
    (c : MajorSeminaryTrainingCase)
    (missing : Not (c.facts.facts.eventOccurred c.episcopalJudgment c.episcopalJudgmentAt) ∨
      Not (c.bishopCompetentForFormationCourse c.bishop c.diocese c.candidate c.formationCourse c.episcopalJudgmentAt) ∨
      Not (c.judgmentOperativeForCourse c.episcopalJudgment c.candidate c.formationCourse c.formationTime c.assessedAt)) :
    Not (ShorterMajorSeminaryFormationByCanon235p1 c) := by
  intro h
  have judgment := h.2.1
  rcases missing with no | no | no
  · exact no judgment.2.1
  · exact no judgment.2.2.2.1
  · exact no judgment.2.2.2.2.2
#print axioms worker1_c235p1_no_actual_competent_operative_judgment_no_exception

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p1_unverified_distinct_years_no_shorter_route
    (c : MajorSeminaryTrainingCase) (_claimedFour : c.completedDistinctSeminaryYears = 4)
    (missing : Not (c.verifiedDistinctSeminaryYears c.candidate c.formationCourse c.formationTime c.trainingPeriods c.completedDistinctSeminaryYears)) :
    Not (ShorterMajorSeminaryFormationByCanon235p1 c) := fun h => missing h.2.2.1
#print axioms worker1_c235p1_unverified_distinct_years_no_shorter_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p1_duration_without_same_course_spiritual_or_duties_formation_not_fulfilled
    (c : MajorSeminaryTrainingCase) (duration : MajorSeminaryDurationByCanon235p1 c)
    (missing : Not (c.suitableSpiritualFormationDelivered c.candidate c.formationCourse c.formationTime c.trainingPeriods) ∨
      Not (c.properPriestlyDutiesPreparationDelivered c.candidate c.formationCourse c.formationTime c.trainingPeriods)) :
    MajorSeminaryDurationByCanon235p1 c ∧ Not (MajorSeminaryFormationDutyFulfilledByCanon235p1 c) := by
  refine ⟨duration,?_⟩
  intro h
  exact missing.elim (fun no => no h.2.2.1) (fun no => no h.2.2.2)
#print axioms worker1_c235p1_duration_without_same_course_spiritual_or_duties_formation_not_fulfilled


-- CIC:235:p2@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p2_bishop_duty_without_actual_entrustment
    (c : OutsideSeminaryFormationCase) (residence : LegitimateOutsideSeminaryResidenceByCanon235p2 c)
    (bishop : c.competentDiocesanBishopForCandidateAt c.bishop c.diocese c.candidate c.formationCourse c.assessedAt)
    (notEntrusted : Not (ActualOutsideSeminaryEntrustmentByCanon235p2 c)) :
    OutsideSeminaryFormationByCanon235p2 c ∧ Not (OutsideSeminarySupervisionDutyByCanon235p2 c) :=
  ⟨⟨residence,bishop⟩,fun h => notEntrusted h.1.2.1⟩
#print axioms worker1_c235p2_bishop_duty_without_actual_entrustment

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p2_no_legitimate_external_residence_no_bishop_duty_route
    (c : OutsideSeminaryFormationCase)
    (missing : Not (c.legitimatelyResidesOutsideSeminaryAt c.candidate c.diocese c.residence c.formationCourse c.assessedAt)) :
    Not (OutsideSeminaryFormationByCanon235p2 c) := fun h => missing h.1.2
#print axioms worker1_c235p2_no_legitimate_external_residence_no_bishop_duty_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p2_no_piety_or_suitability_no_qualified_entrustment
    (c : OutsideSeminaryFormationCase) (actual : ActualOutsideSeminaryEntrustmentByCanon235p2 c)
    (missing : Not (c.piousPriestForCandidateAt c.priest c.candidate c.formationCourse c.entrustmentAt) ∨
      Not (c.suitablePriestForCandidateAt c.priest c.candidate c.formationCourse c.entrustmentAt)) :
    ActualOutsideSeminaryEntrustmentByCanon235p2 c ∧ Not (QualifiedOutsideSeminaryEntrustmentByCanon235p2 c) := by
  refine ⟨actual,?_⟩
  intro h
  exact missing.elim (fun no => no h.2.2.2.2.1) (fun no => no h.2.2.2.2.2)
#print axioms worker1_c235p2_no_piety_or_suitability_no_qualified_entrustment

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p2_priest_duty_from_actual_operative_same_candidate_assignment
    (c : OutsideSeminaryFormationCase) (qualified : QualifiedOutsideSeminaryEntrustmentByCanon235p2 c)
    (priest : c.priestAt c.priest c.assessedAt)
    (operative : c.entrustmentOperativeAt c.entrustment c.priest c.candidate c.residence c.formationCourse c.assessedAt)
    (notSupervised : Not (ActualOutsideSeminarySupervisionByCanon235p2 c)) :
    OutsideSeminarySupervisionDutyByCanon235p2 c ∧ Not (ActualOutsideSeminarySupervisionByCanon235p2 c) :=
  ⟨⟨qualified,priest,operative⟩,notSupervised⟩
#print axioms worker1_c235p2_priest_duty_from_actual_operative_same_candidate_assignment

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p2_other_candidate_or_expired_mandate_not_enough
    (c : OutsideSeminaryFormationCase) (other : CanonLaw.Ontology.PhysicalPersonId)
    (_distinct : other ≠ c.candidate)
    (_other : c.entrustmentOperativeAt c.entrustment c.priest other c.residence c.formationCourse c.assessedAt)
    (missing : Not (c.entrustmentOperativeAt c.entrustment c.priest c.candidate c.residence c.formationCourse c.assessedAt)) :
    Not (OutsideSeminarySupervisionDutyByCanon235p2 c) := fun h => missing h.2.2
#print axioms worker1_c235p2_other_candidate_or_expired_mandate_not_enough

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p2_actual_distinct_spiritual_and_discipline_oversight_without_outcome
    (c : OutsideSeminaryFormationCase) (_different : c.spiritualSupervisionAct ≠ c.disciplineSupervisionAct)
    (spiritualTime : c.spiritualSupervisionAt.tick <= c.assessedAt.tick)
    (spiritualAct : c.facts.facts.eventOccurred c.spiritualSupervisionAct c.spiritualSupervisionAt)
    (spiritual : c.diligentlyOverseesSpiritualLifeFormation c.spiritualSupervisionAct c.priest c.candidate c.residence c.formationCourse c.spiritualSupervisionAt)
    (disciplineTime : c.disciplineSupervisionAt.tick <= c.assessedAt.tick)
    (disciplineAct : c.facts.facts.eventOccurred c.disciplineSupervisionAct c.disciplineSupervisionAt)
    (discipline : c.diligentlyOverseesDisciplineFormation c.disciplineSupervisionAct c.priest c.candidate c.residence c.formationCourse c.disciplineSupervisionAt)
    (noOutcome : Not (ActualOutsideSeminaryFormationOutcomeByCanon235p2 c)) :
    ActualOutsideSeminarySupervisionByCanon235p2 c ∧ Not (ActualOutsideSeminaryFormationOutcomeByCanon235p2 c) :=
  ⟨⟨spiritualTime,spiritualAct,spiritual,disciplineTime,disciplineAct,discipline⟩,noOutcome⟩
#print axioms worker1_c235p2_actual_distinct_spiritual_and_discipline_oversight_without_outcome

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c235p2_spiritual_oversight_alone_insufficient
    (c : OutsideSeminaryFormationCase)
    (_spiritual : c.diligentlyOverseesSpiritualLifeFormation c.spiritualSupervisionAct c.priest c.candidate c.residence c.formationCourse c.spiritualSupervisionAt)
    (noDiscipline : Not (c.diligentlyOverseesDisciplineFormation c.disciplineSupervisionAct c.priest c.candidate c.residence c.formationCourse c.disciplineSupervisionAt)) :
    Not (ActualOutsideSeminarySupervisionByCanon235p2 c) := fun h => noDiscipline h.2.2.2.2.2
#print axioms worker1_c235p2_spiritual_oversight_alone_insufficient


-- CIC:236:main@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236_main_duties_without_delivered_formation_or_governing_norm
    (c : PermanentDeaconFormationCase)
    (aspiration : c.aspiresToPermanentDiaconateAt c.candidate c.diocese c.program c.assessedAt)
    (noNorm : Not (GoverningPermanentDeaconConferencePrescriptByCanon236 c))
    (noFormation : Not (ActualPermanentDeaconSpiritualFormationByCanon236 c))
    (noInstruction : Not (ActualPermanentDeaconProperDutiesInstructionByCanon236 c)) :
    PermanentDeaconSpiritualFormationDutyByCanon236 c ∧ PermanentDeaconProperDutiesInstructionDutyByCanon236 c ∧
    Not (GoverningPermanentDeaconConferencePrescriptByCanon236 c) ∧ Not (ActualPermanentDeaconSpiritualFormationByCanon236 c) ∧
    Not (ActualPermanentDeaconProperDutiesInstructionByCanon236 c) :=
  ⟨aspiration,aspiration,noNorm,noFormation,noInstruction⟩
#print axioms worker1_c236_main_duties_without_delivered_formation_or_governing_norm

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236_main_no_permanent_diaconal_aspiration_no_specific_duty
    (c : PermanentDeaconFormationCase)
    (missing : Not (c.aspiresToPermanentDiaconateAt c.candidate c.diocese c.program c.assessedAt)) :
    Not (PermanentDeaconSpiritualFormationDutyByCanon236 c) ∧ Not (PermanentDeaconProperDutiesInstructionDutyByCanon236 c) :=
  ⟨missing,missing⟩
#print axioms worker1_c236_main_no_permanent_diaconal_aspiration_no_specific_duty

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236_main_other_conference_or_wrong_prescript_not_governing
    (c : PermanentDeaconFormationCase) (other : CanonLaw.Ontology.InstitutionId)
    (_distinct : other ≠ c.conference) (_otherCompetent : c.competentConferenceForDioceseAt other c.diocese c.assessedAt)
    (missing : Not (c.competentConferenceForDioceseAt c.conference c.diocese c.assessedAt) ∨
      Not (c.conferencePrescriptGovernsProgramAt c.conference c.diocese c.program c.conferencePrescript c.assessedAt)) :
    Not (GoverningPermanentDeaconConferencePrescriptByCanon236 c) :=
  fun h => missing.elim (fun no => no h.1) (fun no => no h.2)
#print axioms worker1_c236_main_other_conference_or_wrong_prescript_not_governing

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236_main_governing_prescript_must_be_followed
    (c : PermanentDeaconFormationCase) (governs : GoverningPermanentDeaconConferencePrescriptByCanon236 c)
    (notFollowed : Not (c.programFollowsConferencePrescriptAt c.candidate c.conference c.program c.conferencePrescript c.assessedAt)) :
    GoverningPermanentDeaconConferencePrescriptByCanon236 c ∧ Not (ConferenceConformingDeaconProgramByCanon236 c) :=
  ⟨governs,fun h => notFollowed h.2⟩
#print axioms worker1_c236_main_governing_prescript_must_be_followed

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236_main_conforming_program_both_delivered_components
    (c : PermanentDeaconFormationCase) (duty : PermanentDeaconGeneralFormationByCanon236 c)
    (conforms : ConferenceConformingDeaconProgramByCanon236 c)
    (_eventsDistinct : c.spiritualFormationAct ≠ c.dutiesInstructionAct)
    (spiritual : ActualPermanentDeaconSpiritualFormationByCanon236 c)
    (instruction : ActualPermanentDeaconProperDutiesInstructionByCanon236 c) :
    PermanentDeaconGeneralFormationFulfilledByCanon236 c := ⟨duty,conforms,spiritual,instruction⟩
#print axioms worker1_c236_main_conforming_program_both_delivered_components

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236_main_other_candidate_instruction_not_same_scope
    (c : PermanentDeaconFormationCase) (other : CanonLaw.Ontology.PhysicalPersonId)
    (_distinct : other ≠ c.candidate)
    (_otherInstruction : c.receivedInstructionInProperDiaconalDuties c.dutiesInstructionAct other c.diocese c.program c.dutiesInstructionAt)
    (missing : Not (c.receivedInstructionInProperDiaconalDuties c.dutiesInstructionAct c.candidate c.diocese c.program c.dutiesInstructionAt)) :
    Not (PermanentDeaconGeneralFormationFulfilledByCanon236 c) := fun h => missing h.2.2.2.2.2
#print axioms worker1_c236_main_other_candidate_instruction_not_same_scope


-- CIC:236:maini1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n1_house_duty_without_actual_residence
    (c : YoungPermanentDeaconFormationCase) (young : YoungPermanentDiaconateAspirantByCanon236i1 c)
    (reviewed : c.exceptionReviewComplete c.training.formation.candidate c.training.formation.diocese c.training.formation.program c.training.formation.assessedAt)
    (noException : Not (AnyHouseFormationExceptionByCanon236i1 c))
    (notResident : Not (ActualThreeYearHouseResidenceByCanon236i1 c)) :
    YoungDeaconFormationByCanon236i1 c ∧ Not (OrdinaryHouseFormationFulfilledByCanon236i1 c) :=
  ⟨⟨young,reviewed,noException⟩,fun h => notResident h.2⟩
#print axioms worker1_c236n1_house_duty_without_actual_residence

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n1_three_verified_years_in_same_qualifying_house_meets_floor
    (c : YoungPermanentDeaconFormationCase)
    (positive : c.residencePeriod.start.tick < c.residencePeriod.finish.tick)
    (start : c.training.formalTrainingPeriod.start.tick <= c.residencePeriod.start.tick)
    (finish : c.residencePeriod.finish.tick <= c.training.formalTrainingPeriod.finish.tick)
    (past : c.residencePeriod.finish.tick <= c.training.formation.assessedAt.tick)
    (house : c.specialFormationHouseDuring c.house c.training.formation.diocese c.training.formation.program c.residencePeriod)
    (lived : c.livedInFormationHouseDuring c.training.formation.candidate c.house c.training.formation.program c.residencePeriod)
    (verified : c.verifiedResidenceYears c.training.formation.candidate c.house c.training.formation.program c.residencePeriod c.residenceYears)
    (year : c.residenceYears = 3) : ActualThreeYearHouseResidenceByCanon236i1 c :=
  ⟨positive,start,finish,past,house,lived,verified,by rw [year]; exact Nat.le_refl 3⟩
#print axioms worker1_c236n1_three_verified_years_in_same_qualifying_house_meets_floor

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n1_two_house_years_do_not_meet_residence_floor
    (c : YoungPermanentDeaconFormationCase) (years : c.residenceYears = 2) :
    Not (ActualThreeYearHouseResidenceByCanon236i1 c) := by
  intro h
  have floor := h.2.2.2.2.2.2.2
  rw [years] at floor
  omega
#print axioms worker1_c236n1_two_house_years_do_not_meet_residence_floor

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n1_unselected_actual_exception_also_blocks_ordinary_duty
    (c : YoungPermanentDeaconFormationCase)
    (differentDecision : CanonLaw.Ontology.EventId) (_distinct : differentDecision ≠ c.exceptionDecision)
    (_selectedInvalid : Not (BishopHouseFormationExceptionByCanon236i1 c))
    (otherValid : QualifiedHouseFormationExceptionDecisionByCanon236i1 c c.bishop differentDecision c.exceptionDecisionAt) :
    Not (YoungDeaconFormationByCanon236i1 c) :=
  fun h => h.2.2 ⟨c.bishop,differentDecision,c.exceptionDecisionAt,otherValid⟩
#print axioms worker1_c236n1_unselected_actual_exception_also_blocks_ordinary_duty

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n1_grave_reason_decision_needs_actual_competent_operative_act
    (c : YoungPermanentDeaconFormationCase)
    (missing : Not (c.training.formation.facts.facts.eventOccurred c.exceptionDecision c.exceptionDecisionAt) ∨
      Not (c.competentDiocesanBishopAt c.bishop c.training.formation.diocese c.training.formation.candidate c.training.formation.program c.exceptionDecisionAt) ∨
      Not (c.exceptionOperativeForCandidate c.exceptionDecision c.training.formation.candidate c.training.formation.diocese c.training.formation.program c.training.formation.assessedAt)) :
    Not (AlternativeHouseFormationFulfilledByCanon236i1 c) := by
  intro h
  rcases missing with no | no | no
  · exact no h.1.2.2.1
  · exact no h.1.2.2.2.1
  · exact no h.1.2.2.2.2.2
#print axioms worker1_c236n1_grave_reason_decision_needs_actual_competent_operative_act

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n1_alternative_residence_does_not_waive_three_formal_years
    (c : YoungPermanentDeaconFormationCase)
    (alternative : AlternativeHouseFormationFulfilledByCanon236i1 c)
    (twoFormalYears : c.training.completedFormalTrainingYears = 2) :
    AlternativeHouseFormationFulfilledByCanon236i1 c ∧ Not (YoungDeaconFormationFulfilledUnderRatio1998 c) := by
  refine ⟨alternative,?_⟩
  intro h
  have floor := h.2.1.2.2.2
  rw [twoFormalYears] at floor
  omega
#print axioms worker1_c236n1_alternative_residence_does_not_waive_three_formal_years

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n1_both_residence_routes_still_need_general_formation
    (c : YoungPermanentDeaconFormationCase)
    (training : ThreeYearPermanentDeaconTrainingByRatio1998 c.training)
    (general : PermanentDeaconGeneralFormationFulfilledByCanon236 c.training.formation)
    (someResidence : OrdinaryHouseFormationFulfilledByCanon236i1 c ∨ AlternativeHouseFormationFulfilledByCanon236i1 c) :
    YoungDeaconFormationFulfilledUnderRatio1998 c := ⟨general,training,someResidence⟩
#print axioms worker1_c236n1_both_residence_routes_still_need_general_formation

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n1_unreviewed_grave_reason_scope_no_ordinary_duty_inference
    (c : YoungPermanentDeaconFormationCase)
    (unreviewed : Not (c.exceptionReviewComplete c.training.formation.candidate c.training.formation.diocese c.training.formation.program c.training.formation.assessedAt)) :
    Not (YoungDeaconFormationByCanon236i1 c) := fun h => unreviewed h.2.1
#print axioms worker1_c236n1_unreviewed_grave_reason_scope_no_ordinary_duty_inference


-- CIC:236:maini2@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n2_mature_states_celibate_and_married_both_qualify
    (c : MaturePermanentDeaconFormationCase) (aspiration : PermanentDeaconGeneralFormationByCanon236 c.training.formation)
    (mature : c.matureManAt c.training.formation.candidate c.training.formation.assessedAt)
    (celibate : c.stateOfLifeAt c.training.formation.candidate .celibate c.training.formation.assessedAt)
    (married : c.stateOfLifeAt c.training.formation.candidate .married c.training.formation.assessedAt) :
    MatureDeaconFormationByCanon236i2 {c with stateOfLife := .celibate} ∧
    MatureDeaconFormationByCanon236i2 {c with stateOfLife := .married} :=
  ⟨⟨aspiration,mature,celibate⟩,⟨aspiration,mature,married⟩⟩
#print axioms worker1_c236n2_mature_states_celibate_and_married_both_qualify

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n2_duty_without_actual_completion_or_identified_prescript
    (c : MaturePermanentDeaconFormationCase) (duty : MatureDeaconFormationByCanon236i2 c)
    (missingPlan : Not (ConferenceDefinedMatureDeaconProgramByCanon236i2 c))
    (missingActual : Not (ThreeYearPermanentDeaconTrainingByRatio1998 c.training)) :
    MatureDeaconFormationByCanon236i2 c ∧ Not (ThreeYearMatureDeaconProgramByCanon236i2 c) ∧
      Not (MatureDeaconFormationFulfilledUnderRatio1998 c) :=
  ⟨duty,fun h => missingPlan h.1,fun h => missingActual h.2.1⟩
#print axioms worker1_c236n2_duty_without_actual_completion_or_identified_prescript

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n2_different_conference_duration_fact_no_same_program
    (c : MaturePermanentDeaconFormationCase) (other : CanonLaw.Ontology.InstitutionId)
    (_different : other ≠ c.training.formation.conference)
    (_otherDefinition : c.sameConferenceDefinedProgramDuration other c.training.formation.diocese c.training.formation.program c.training.formation.conferencePrescript c.plannedFormationYears c.training.formation.assessedAt)
    (missing : Not (c.sameConferenceDefinedProgramDuration c.training.formation.conference c.training.formation.diocese c.training.formation.program c.training.formation.conferencePrescript c.plannedFormationYears c.training.formation.assessedAt)) :
    Not (ConferenceDefinedMatureDeaconProgramByCanon236i2 c) := fun h => missing h.2.2
#print axioms worker1_c236n2_different_conference_duration_fact_no_same_program

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n2_exact_three_year_plan_and_three_actual_years
    (c : MaturePermanentDeaconFormationCase) (definedPlan : ConferenceDefinedMatureDeaconProgramByCanon236i2 c)
    (planned : c.plannedFormationYears = 3) (actual : c.training.completedFormalTrainingYears = 3)
    (formation : PermanentDeaconGeneralFormationFulfilledByCanon236 c.training.formation)
    (duration : ThreeYearPermanentDeaconTrainingByRatio1998 c.training) :
    MatureDeaconFormationFulfilledUnderRatio1998 c :=
  ⟨formation,duration,Or.inl ⟨definedPlan,planned⟩,by rw [planned,actual];exact Nat.le_refl 3⟩
#print axioms worker1_c236n2_exact_three_year_plan_and_three_actual_years

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n2_three_year_plan_without_at_least_three_actual_years
    (c : MaturePermanentDeaconFormationCase) (_plan : ThreeYearMatureDeaconProgramByCanon236i2 c)
    (two : c.training.completedFormalTrainingYears = 2) : Not (MatureDeaconFormationFulfilledUnderRatio1998 c) := by
  intro h
  have floor := h.2.1.2.2.2
  rw [two] at floor
  omega
#print axioms worker1_c236n2_three_year_plan_without_at_least_three_actual_years

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n2_longer_plan_needs_qualified_difficulty_and_conference_permission
    (c : MaturePermanentDeaconFormationCase)
    (missing : Not (c.difficultCircumstancesForLongerProgram c.training.formation.candidate c.training.formation.diocese c.training.formation.program c.training.formation.assessedAt) ∨
      Not (c.longerTimetablePermittedByConferencePrescript c.training.formation.conference c.training.formation.candidate c.training.formation.program c.training.formation.conferencePrescript c.plannedFormationYears c.training.formation.assessedAt)) :
    Not (LongerMatureDeaconProgramByRatio1998 c) :=
  fun h => missing.elim (fun no => no h.2.2.1) (fun no => no h.2.2.2)
#print axioms worker1_c236n2_longer_plan_needs_qualified_difficulty_and_conference_permission

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c236n2_qualified_longer_plan_does_not_reduce_its_actual_duration
    (c : MaturePermanentDeaconFormationCase) (longer : LongerMatureDeaconProgramByRatio1998 c)
    (formation : PermanentDeaconGeneralFormationFulfilledByCanon236 c.training.formation)
    (duration : ThreeYearPermanentDeaconTrainingByRatio1998 c.training) :
    (MatureDeaconFormationFulfilledUnderRatio1998 c ↔ c.plannedFormationYears <= c.training.completedFormalTrainingYears) :=
  ⟨fun h => h.2.2.2,fun enough => ⟨formation,duration,Or.inr longer,enough⟩⟩
#print axioms worker1_c236n2_qualified_longer_plan_does_not_reduce_its_actual_duration


-- CIC:237:p1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p1_local_duty_even_if_no_seminary_or_existing_external_route
    (c : DiocesanSeminaryProvisionCase)
    (diocese : c.isDioceseAt c.diocese c.assessedAt)
    (possible : c.localMajorSeminaryPossibleAt c.diocese c.assessedAt)
    (expedient : c.localMajorSeminaryExpedientAt c.diocese c.assessedAt)
    (noLocal : Not (ActualDiocesanMajorSeminaryByCanon237p1 c))
    (_otherAlready : QualifiedInterdiocesanAlternativeByCanon237p1 c) :
    DiocesanSeminaryProvisionByCanon237p1 c ∧ Not (DiocesanSeminaryDutyFulfilledByCanon237p1 c) ∧
    Not (AlternativeSeminaryProvisionDutyByCanon237p1 c) :=
  ⟨⟨diocese,possible,expedient⟩,fun h => noLocal h.2,
    seminary_provision_observes_feasibility_and_expediency c ⟨diocese,possible,expedient⟩⟩
#print axioms worker1_c237p1_local_duty_even_if_no_seminary_or_existing_external_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p1_either_reviewed_failure_triggers_fallback
    (c : DiocesanSeminaryProvisionCase) (diocese : c.isDioceseAt c.diocese c.assessedAt)
    (reviewed : c.localConditionsReviewedAt c.diocese c.assessedAt) :
    (Not (c.localMajorSeminaryPossibleAt c.diocese c.assessedAt) → AlternativeSeminaryProvisionDutyByCanon237p1 c) ∧
    (Not (c.localMajorSeminaryExpedientAt c.diocese c.assessedAt) → AlternativeSeminaryProvisionDutyByCanon237p1 c) :=
  ⟨fun no => ⟨diocese,reviewed,Or.inl no⟩,fun no => ⟨diocese,reviewed,Or.inr no⟩⟩
#print axioms worker1_c237p1_either_reviewed_failure_triggers_fallback

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p1_incomplete_review_not_evidence_of_otherwise
    (c : DiocesanSeminaryProvisionCase) (unsurveyed : Not (c.localConditionsReviewedAt c.diocese c.assessedAt)) :
    Not (AlternativeSeminaryProvisionDutyByCanon237p1 c) := fun h => unsurveyed h.2.1
#print axioms worker1_c237p1_incomplete_review_not_evidence_of_otherwise

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p1_fallback_duty_without_either_performance
    (c : DiocesanSeminaryProvisionCase) (duty : AlternativeSeminaryProvisionDutyByCanon237p1 c)
    (notPlaced : Not (OtherSeminaryEntrustmentsForStudentsByCanon237p1 c))
    (notErected : Not (QualifiedInterdiocesanAlternativeByCanon237p1 c)) :
    AlternativeSeminaryProvisionDutyByCanon237p1 c ∧ Not (AlternativeSeminaryDutyFulfilledByCanon237p1 c) :=
  ⟨duty,fun h => h.2.elim notPlaced notErected⟩
#print axioms worker1_c237p1_fallback_duty_without_either_performance

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p1_either_qualified_alternative_suffices
    (c : DiocesanSeminaryProvisionCase) (duty : AlternativeSeminaryProvisionDutyByCanon237p1 c) :
    (OtherSeminaryEntrustmentsForStudentsByCanon237p1 c → AlternativeSeminaryDutyFulfilledByCanon237p1 c) ∧
    (QualifiedInterdiocesanAlternativeByCanon237p1 c → AlternativeSeminaryDutyFulfilledByCanon237p1 c) :=
  ⟨fun actual => ⟨duty,Or.inl actual⟩,fun actual => ⟨duty,Or.inr actual⟩⟩
#print axioms worker1_c237p1_either_qualified_alternative_suffices

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p1_no_witness_for_one_student_blocks_collective_placement
    (c : DiocesanSeminaryProvisionCase) (student : CanonLaw.Ontology.PhysicalPersonId)
    (qualifying : c.studentPreparesForSacredMinistriesAt student c.diocese c.assessedAt)
    (missing : Not (∃ seminary entrustment entrustedAt,
      ActualOtherSeminaryEntrustmentByCanon237p1 c student seminary entrustment entrustedAt)) :
    Not (OtherSeminaryEntrustmentsForStudentsByCanon237p1 c) := fun h => missing (h.2 student qualifying)
#print axioms worker1_c237p1_no_witness_for_one_student_blocks_collective_placement

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p1_actual_interdiocesan_erection_needs_same_authorized_scope
    (c : DiocesanSeminaryProvisionCase) (actual : ActualInterdiocesanErectionByCanon237p1 c)
    (missing : Not (c.interdiocesanSeminaryServesDioceseAt c.interdiocesanSeminary c.diocese c.assessedAt) ∨
      Not (c.applicableInterdiocesanErectionPrescriptsObserved c.erectionAct c.interdiocesanSeminary c.erectionAt)) :
    ActualInterdiocesanErectionByCanon237p1 c ∧ Not (QualifiedInterdiocesanAlternativeByCanon237p1 c) :=
  ⟨actual,fun h => missing.elim (fun no => no h.2.1) (fun no => no h.2.2)⟩
#print axioms worker1_c237p1_actual_interdiocesan_erection_needs_same_authorized_scope

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p1_actual_same_diocesan_major_seminary_fulfills_local_duty
    (c : DiocesanSeminaryProvisionCase) (duty : DiocesanSeminaryProvisionByCanon237p1 c)
    (actual : ActualDiocesanMajorSeminaryByCanon237p1 c) : DiocesanSeminaryDutyFulfilledByCanon237p1 c :=
  ⟨duty,actual⟩
#print axioms worker1_c237p1_actual_same_diocesan_major_seminary_fulfills_local_duty


-- CIC:237:p2@CIC:237:p2:competentias_2022

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_2022_full_territory_correct_conference_and_wrong_group
    (c : InterdiocesanSeminaryErectionCase) (atTime : CanonLaw.Ontology.Instant)
    (bishop : CanonLaw.Ontology.PhysicalPersonId) (full : c.territoryCoversEntireConference = true)
    (verified : c.conferenceTerritorialScopeVerifiedAt c.conference c.plannedTerritory c.seminary c.proposal c.territoryCoversEntireConference atTime) :
    InterdiocesanSeminaryApplicantByCanon237p2 c (.episcopalConference c.conference) atTime ∧
      Not (InterdiocesanSeminaryApplicantByCanon237p2 c (.interestedBishops [bishop]) atTime) := by
  constructor
  · exact ⟨verified,by simp [full]⟩
  · intro h; have impossible := h.2; simp [full] at impossible
#print axioms worker1_c237p2_2022_full_territory_correct_conference_and_wrong_group

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_2022_partial_territory_exact_bishops_group
    (c : InterdiocesanSeminaryErectionCase) (atTime : CanonLaw.Ontology.Instant)
    (bishops : List CanonLaw.Ontology.PhysicalPersonId) (partialScope : c.territoryCoversEntireConference = false)
    (verified : c.conferenceTerritorialScopeVerifiedAt c.conference c.plannedTerritory c.seminary c.proposal c.territoryCoversEntireConference atTime)
    (notEmpty : bishops ≠ []) (unique : bishops.Nodup)
    (exactGroup : ∀ bishop, bishop ∈ bishops ↔ c.interestedDiocesanBishopAt bishop c.seminary c.plannedTerritory c.proposal atTime) :
    InterdiocesanSeminaryApplicantByCanon237p2 c (.interestedBishops bishops) atTime ∧
      Not (InterdiocesanSeminaryApplicantByCanon237p2 c (.episcopalConference c.conference) atTime) := by
  constructor
  · exact ⟨verified,by simpa [partialScope] using And.intro notEmpty (And.intro unique exactGroup)⟩
  · intro h; have impossible := h.2; simp [partialScope] at impossible
#print axioms worker1_c237p2_2022_partial_territory_exact_bishops_group

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_2022_incomplete_or_unverified_bishops_group_rejected
    (c : InterdiocesanSeminaryErectionCase) (atTime : CanonLaw.Ontology.Instant)
    (bishops : List CanonLaw.Ontology.PhysicalPersonId) (missing : CanonLaw.Ontology.PhysicalPersonId)
    (notFull : c.territoryCoversEntireConference = false)
    (interested : c.interestedDiocesanBishopAt missing c.seminary c.plannedTerritory c.proposal atTime)
    (omitted : Not (missing ∈ bishops)) :
    Not (InterdiocesanSeminaryApplicantByCanon237p2 c (.interestedBishops bishops) atTime) := by
  intro h
  have fullGroup : ∀ bishop, bishop ∈ bishops ↔ c.interestedDiocesanBishopAt bishop c.seminary c.plannedTerritory c.proposal atTime := by
    have hs : bishops ≠ [] ∧ bishops.Nodup ∧
        ∀ bishop, bishop ∈ bishops ↔ c.interestedDiocesanBishopAt bishop c.seminary c.plannedTerritory c.proposal atTime := by simpa [notFull] using h.2
    exact hs.2.2
  exact omitted ((fullGroup missing).mpr interested)
#print axioms worker1_c237p2_2022_incomplete_or_unverified_bishops_group_rejected

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_2022_received_at_erection_not_prior
    (c : InterdiocesanSeminaryErectionCase) (receipt : ApostolicSeminaryInterventionReceipt)
    (atErection : receipt.obtainedAt = c.erectionAt) :
    Not (PriorApostolicSeminaryInterventionByCanon237p2 c .confirmation .erection receipt) := by
  intro h
  have before := h.2.1
  rw [atErection] at before
  exact Nat.lt_irrefl _ before
#print axioms worker1_c237p2_2022_received_at_erection_not_prior

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_2022_prior_issue_without_receipt_or_operativeness_not_enough
    (c : InterdiocesanSeminaryErectionCase) (r : ApostolicSeminaryInterventionReceipt)
    (target : SeminaryApostolicInterventionObject)
    (missing : Not (c.facts.facts.eventOccurred r.receiptEvent r.obtainedAt) ∨
      Not (c.interventionOperativeAt r.issueEvent c.seminary c.proposal target c.erectionAt)) :
    Not (PriorApostolicSeminaryInterventionByCanon237p2 c .confirmation target r) := by
  intro h
  exact missing.elim (fun no => no h.2.2.2.2.1) (fun no => no h.2.2.2.2.2.2.2.2)
#print axioms worker1_c237p2_2022_prior_issue_without_receipt_or_operativeness_not_enough

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_2022_prior_confirmation_both_targets_without_actual_erection
    (c : InterdiocesanSeminaryErectionCase) (erectionReceipt statutesReceipt : ApostolicSeminaryInterventionReceipt)
    (proposal : c.interdiocesanSeminaryProposalAt c.seminary c.proposal c.plannedTerritory c.erectionAt)
    (erection : PriorApostolicSeminaryInterventionByCanon237p2 c .confirmation .erection erectionReceipt)
    (statutes : PriorApostolicSeminaryInterventionByCanon237p2 c .confirmation (.statutes c.statutes) statutesReceipt)
    (notErected : Not (ActualInterdiocesanSeminaryErectionByCanon237p2 c)) :
    InterdiocesanErectionByCanon237p2Revised2022 c ∧ Not (ActualErectionMeetsRevisedCanon237p2Gate c) :=
  ⟨⟨proposal,⟨erectionReceipt,erection⟩,⟨statutesReceipt,statutes⟩⟩,fun h => notErected h.1⟩
#print axioms worker1_c237p2_2022_prior_confirmation_both_targets_without_actual_erection

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_2022_approval_of_erection_or_different_statutes_no_confirmed_erection
    (c : InterdiocesanSeminaryErectionCase) (otherStatutes : String) (_distinct : otherStatutes ≠ c.statutes)
    (proposal : c.interdiocesanSeminaryProposalAt c.seminary c.proposal c.plannedTerritory c.erectionAt)
    (_onlyApproval : HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval .erection)
    (_otherConfirmed : HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation (.statutes otherStatutes))
    (missingCurrent : Not (HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation (.statutes c.statutes))) :
    ErectionProhibitedByRevisedCanon237p2 c ∧ Not (InterdiocesanErectionByCanon237p2Revised2022 c) :=
  ⟨⟨proposal,Or.inr missingCurrent⟩,fun h => missingCurrent h.2.2⟩
#print axioms worker1_c237p2_2022_approval_of_erection_or_different_statutes_no_confirmed_erection

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_2022_actual_erection_missing_confirmation_unsatisfied_gate
    (c : InterdiocesanSeminaryErectionCase) (actual : ActualInterdiocesanSeminaryErectionByCanon237p2 c)
    (missing : Not (HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation .erection)) :
    ActualInterdiocesanSeminaryErectionByCanon237p2 c ∧ Not (ActualErectionMeetsRevisedCanon237p2Gate c) :=
  ⟨actual,fun h => missing h.2.2.1⟩
#print axioms worker1_c237p2_2022_actual_erection_missing_confirmation_unsatisfied_gate


-- CIC:237:p2@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_archive_prior_approval_both_targets_before_actual_erection
    (c : InterdiocesanSeminaryErectionCase) (erectionReceipt statuteReceipt : ApostolicSeminaryInterventionReceipt)
    (proposal : c.interdiocesanSeminaryProposalAt c.seminary c.proposal c.plannedTerritory c.erectionAt)
    (approvedErection : PriorApostolicSeminaryInterventionByCanon237p2 c .approval .erection erectionReceipt)
    (approvedStatute : PriorApostolicSeminaryInterventionByCanon237p2 c .approval (.statutes c.statutes) statuteReceipt)
    (notErected : Not (ActualInterdiocesanSeminaryErectionByCanon237p2 c)) :
    InterdiocesanErectionByCanon237p2Archive c ∧ Not (ActualErectionMeetsArchiveCanon237p2Gate c) :=
  ⟨⟨proposal,⟨erectionReceipt,approvedErection⟩,⟨statuteReceipt,approvedStatute⟩⟩,fun h => notErected h.1⟩
#print axioms worker1_c237p2_archive_prior_approval_both_targets_before_actual_erection

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_archive_revised_confirmation_not_substitute_for_prior_approval
    (c : InterdiocesanSeminaryErectionCase) (revised : InterdiocesanErectionByCanon237p2Revised2022 c)
    (unapproved : Not (HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval .erection)) :
    InterdiocesanErectionByCanon237p2Revised2022 c ∧ ErectionProhibitedByArchiveCanon237p2 c ∧
      Not (InterdiocesanErectionByCanon237p2Archive c) :=
  ⟨revised,⟨revised.1,Or.inl unapproved⟩,fun h => unapproved h.2.1⟩
#print axioms worker1_c237p2_archive_revised_confirmation_not_substitute_for_prior_approval

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_archive_prior_approval_not_substitute_for_revised_confirmation
    (c : InterdiocesanSeminaryErectionCase) (archiveGate : InterdiocesanErectionByCanon237p2Archive c)
    (unconfirmed : Not (HasPriorApostolicSeminaryInterventionByCanon237p2 c .confirmation (.statutes c.statutes))) :
    InterdiocesanErectionByCanon237p2Archive c ∧ ErectionProhibitedByRevisedCanon237p2 c ∧
      Not (InterdiocesanErectionByCanon237p2Revised2022 c) :=
  ⟨archiveGate,⟨archiveGate.1,Or.inr unconfirmed⟩,fun h => unconfirmed h.2.2⟩
#print axioms worker1_c237p2_archive_prior_approval_not_substitute_for_revised_confirmation

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_archive_neither_wrong_statutes_nor_actual_erection_fills_gate
    (c : InterdiocesanSeminaryErectionCase) (other : String) (_different : other ≠ c.statutes)
    (_otherApproved : HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval (.statutes other))
    (actual : ActualInterdiocesanSeminaryErectionByCanon237p2 c)
    (notThisApproval : Not (HasPriorApostolicSeminaryInterventionByCanon237p2 c .approval (.statutes c.statutes))) :
    ActualInterdiocesanSeminaryErectionByCanon237p2 c ∧ Not (ActualErectionMeetsArchiveCanon237p2Gate c) :=
  ⟨actual,fun h => notThisApproval h.2.2.2⟩
#print axioms worker1_c237p2_archive_neither_wrong_statutes_nor_actual_erection_fills_gate

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_archive_approval_obtained_at_erection_not_prior
    (c : InterdiocesanSeminaryErectionCase) (receipt : ApostolicSeminaryInterventionReceipt)
    (simultaneous : receipt.obtainedAt = c.erectionAt) :
    Not (PriorApostolicSeminaryInterventionByCanon237p2 c .approval (.statutes c.statutes) receipt) := by
  intro h
  have before := h.2.1
  rw [simultaneous] at before
  exact Nat.lt_irrefl _ before
#print axioms worker1_c237p2_archive_approval_obtained_at_erection_not_prior

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_archive_wrong_recipients_or_unissued_act_no_receipt_witness
    (c : InterdiocesanSeminaryErectionCase) (receipt : ApostolicSeminaryInterventionReceipt)
    (missing : Not (InterdiocesanSeminaryApplicantByCanon237p2 c receipt.applicant receipt.obtainedAt) ∨
      Not (c.facts.facts.eventOccurred receipt.issueEvent receipt.issueAt)) :
    Not (PriorApostolicSeminaryInterventionByCanon237p2 c .approval .erection receipt) :=
  fun h => missing.elim (fun no => no h.2.2.1) (fun no => no h.2.2.2.1)
#print axioms worker1_c237p2_archive_wrong_recipients_or_unissued_act_no_receipt_witness

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c237p2_archive_complete_actual_erection_meets_only_its_gate
    (c : InterdiocesanSeminaryErectionCase) (actual : ActualInterdiocesanSeminaryErectionByCanon237p2 c)
    (archived : InterdiocesanErectionByCanon237p2Archive c)
    (missing : Not (InterdiocesanErectionByCanon237p2Revised2022 c)) :
    ActualErectionMeetsArchiveCanon237p2Gate c ∧ Not (ActualErectionMeetsRevisedCanon237p2Gate c) :=
  ⟨⟨actual,archived⟩,fun h => missing h.2⟩
#print axioms worker1_c237p2_archive_complete_actual_erection_meets_only_its_gate


-- CIC:238:p1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p1_ipso_iure_personality_without_separate_grant
    (c : SeminaryPersonalityAcquisitionCase) (lawful : LegitimateSeminaryErectionByCanon238p1 c)
    (noGrant : Not (c.separateCanonicalPersonalityGrantAt c.seminary c.erectionAt)) :
    SeminaryPersonalityByCanon238p1 c ∧ Not (c.separateCanonicalPersonalityGrantAt c.seminary c.erectionAt) :=
  ⟨lawful,noGrant⟩
#print axioms worker1_c238p1_ipso_iure_personality_without_separate_grant

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p1_proposal_gate_not_a_completed_erection_for_personality
    (c : SeminaryPersonalityAcquisitionCase) (proposal : InterdiocesanSeminaryErectionCase)
    (_sameSeminary : proposal.seminary = c.seminary) (_sameErection : proposal.erection = c.erectionAct)
    (_gate : InterdiocesanErectionByCanon237p2Revised2022 proposal)
    (unerected : Not (ActualSeminaryErectionByCanon238p1 c)) :
    Not (SeminaryPersonalityByCanon238p1 c) := fun h => unerected h.1
#print axioms worker1_c238p1_proposal_gate_not_a_completed_erection_for_personality

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p1_actual_erection_without_qualified_legitimacy_insufficient
    (c : SeminaryPersonalityAcquisitionCase) (actual : ActualSeminaryErectionByCanon238p1 c)
    (missing : Not (c.canonicallyLegitimateErectionAt c.erectionAct c.seminary c.erectionAt)) :
    ActualSeminaryErectionByCanon238p1 c ∧ Not (SeminaryPersonalityByCanon238p1 c) :=
  ⟨actual,fun h => missing h.2⟩
#print axioms worker1_c238p1_actual_erection_without_qualified_legitimacy_insufficient

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p1_other_seminary_erection_cannot_confer_this_personality
    (c : SeminaryPersonalityAcquisitionCase) (other : CanonLaw.Ontology.InstitutionId)
    (_distinct : other ≠ c.seminary)
    (_otherLawful : LegitimateSeminaryErectionByCanon238p1 {c with seminary := other})
    (missing : Not (c.isSeminaryErectedBy c.erectionAct c.seminary c.erectionAt)) :
    Not (SeminaryPersonalityByCanon238p1 c) := fun h => missing h.1.2
#print axioms worker1_c238p1_other_seminary_erection_cannot_confer_this_personality

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p1_personhood_and_canonical_identity_are_separate
    (c : SeminaryPersonalityAcquisitionCase) (ipso : SeminaryPersonalityByCanon238p1 c)
    (notIdentified : Not (c.canonicalIdentityOfSeminaryAt c.canonicalPerson c.seminary c.erectionAt)) :
    SeminaryPersonalityByCanon238p1 c ∧ Not (IdentifiedSeminaryJuridicPersonByCanon238p1 c) :=
  ⟨ipso,fun h => notIdentified h.2⟩
#print axioms worker1_c238p1_personhood_and_canonical_identity_are_separate

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p1_later_personality_requires_continuity_without_rewriting_erection
    (c : SeminaryPersonalityAcquisitionCase) (atTime : CanonLaw.Ontology.Instant)
    (ipso : SeminaryPersonalityByCanon238p1 c) (notBefore : c.erectionAt.tick <= atTime.tick) :
    (ContinuingSeminaryPersonalityByCanon238p1 c atTime ↔
      c.personalitySurvivesCanonicalExtinctionRulesAt c.seminary c.erectionAt atTime) :=
  ⟨fun h => h.2.2,fun survives => ⟨ipso,notBefore,survives⟩⟩
#print axioms worker1_c238p1_later_personality_requires_continuity_without_rewriting_erection


-- CIC:238:p2@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p2_ordinary_rectorship_without_exercise
    (c : SeminaryRectorRepresentationCase) (scope : SeminaryAffairRepresentationScopeByCanon238p2 c)
    (reviewed : c.exceptionSurveyCompleteAt c.personality.seminary c.affair c.assessedAt)
    (noException : Not (AnySeminaryRepresentationExceptionByCanon238p2 c))
    (notActual : Not (ActualRectorRepresentationByCanon238p2 c)) :
    RectorRepresentationByCanon238p2 c ∧ Not (ActualRepresentationOnOrdinaryRectorRouteByCanon238p2 c) :=
  ⟨⟨scope,reviewed,noException⟩,fun h => notActual h.2⟩
#print axioms worker1_c238p2_ordinary_rectorship_without_exercise

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p2_any_operative_same_affair_exception_blocks_ordinary_route
    (c : SeminaryRectorRepresentationCase) (act : CanonLaw.Ontology.EventId)
    (authority : Sum CanonLaw.Ontology.PhysicalPersonId CanonLaw.Ontology.InstitutionId)
    (issuedAt : CanonLaw.Ontology.Instant)
    (exception : ParticularSeminaryRepresentationExceptionByCanon238p2 c act authority issuedAt) :
    Not (RectorRepresentationByCanon238p2 c) := fun h => h.2.2 ⟨act,authority,issuedAt,exception⟩
#print axioms worker1_c238p2_any_operative_same_affair_exception_blocks_ordinary_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p2_operative_exception_is_specific_to_its_affair
    (c : SeminaryRectorRepresentationCase) (act : CanonLaw.Ontology.EventId)
    (authority : Sum CanonLaw.Ontology.PhysicalPersonId CanonLaw.Ontology.InstitutionId)
    (issuedAt : CanonLaw.Ontology.Instant) (other : String) (_distinct : other ≠ c.affair)
    (_otherException : ParticularSeminaryRepresentationExceptionByCanon238p2 {c with affair := other} act authority issuedAt)
    (noneHere : Not (AnySeminaryRepresentationExceptionByCanon238p2 c))
    (scope : SeminaryAffairRepresentationScopeByCanon238p2 c)
    (reviewed : c.exceptionSurveyCompleteAt c.personality.seminary c.affair c.assessedAt) :
    RectorRepresentationByCanon238p2 c := ⟨scope,reviewed,noneHere⟩
#print axioms worker1_c238p2_operative_exception_is_specific_to_its_affair

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p2_unreviewed_not_default_even_when_one_exception_inoperative
    (c : SeminaryRectorRepresentationCase) (act : CanonLaw.Ontology.EventId)
    (_inoperative : Not (c.exceptionOperativeForAffairAt act c.personality.seminary c.affair c.assessedAt))
    (unreviewed : Not (c.exceptionSurveyCompleteAt c.personality.seminary c.affair c.assessedAt)) :
    Not (RectorRepresentationByCanon238p2 c) := fun h => unreviewed h.2.1
#print axioms worker1_c238p2_unreviewed_not_default_even_when_one_exception_inoperative

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p2_unqualified_authority_or_expired_exception_no_exception_witness
    (c : SeminaryRectorRepresentationCase) (act : CanonLaw.Ontology.EventId)
    (authority : Sum CanonLaw.Ontology.PhysicalPersonId CanonLaw.Ontology.InstitutionId)
    (issuedAt : CanonLaw.Ontology.Instant)
    (missing : Not (c.authorityCompetentForAffairAt authority c.personality.seminary c.affair issuedAt) ∨
      Not (c.exceptionOperativeForAffairAt act c.personality.seminary c.affair c.assessedAt)) :
    Not (ParticularSeminaryRepresentationExceptionByCanon238p2 c act authority issuedAt) :=
  fun h => missing.elim (fun no => no h.2.2.1) (fun no => no h.2.2.2.2)
#print axioms worker1_c238p2_unqualified_authority_or_expired_exception_no_exception_witness

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p2_another_seminary_rectorship_not_ordinary_route
    (c : SeminaryRectorRepresentationCase) (other : CanonLaw.Ontology.InstitutionId) (_distinct : other ≠ c.personality.seminary)
    (_otherRector : c.rectorOfSeminaryAt c.rector other c.assessedAt)
    (missing : Not (c.rectorOfSeminaryAt c.rector c.personality.seminary c.assessedAt)) :
    Not (RectorRepresentationByCanon238p2 c) := fun h => missing h.1.2.2.1
#print axioms worker1_c238p2_another_seminary_rectorship_not_ordinary_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c238p2_actual_acts_with_operative_exception_not_qualified_ordinary
    (c : SeminaryRectorRepresentationCase) (actual : ActualRectorRepresentationByCanon238p2 c)
    (exception : AnySeminaryRepresentationExceptionByCanon238p2 c) :
    ActualRectorRepresentationByCanon238p2 c ∧ Not (ActualRepresentationOnOrdinaryRectorRouteByCanon238p2 c) :=
  ⟨actual,fun h => h.1.2.2 exception⟩
#print axioms worker1_c238p2_actual_acts_with_operative_exception_not_qualified_ordinary


-- CIC:239:p1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p1_rectorship_and_finance_office_duties_before_provision
    (c : SeminaryStaffingCase) (seminary : c.seminaryAt c.seminary c.assessedAt)
    (noRector : Not (SeminaryOfficeProvidedByCanon239p1 c .rector))
    (noFinance : Not (SeminaryOfficeProvidedByCanon239p1 c .financeOfficer)) :
    SeminaryStaffingByCanon239p1 c .rector ∧ SeminaryStaffingByCanon239p1 c .financeOfficer ∧
    Not (SeminaryOfficeProvidedByCanon239p1 c .rector) ∧ Not (SeminaryOfficeProvidedByCanon239p1 c .financeOfficer) :=
  ⟨⟨seminary,True.intro⟩,⟨seminary,True.intro⟩,noRector,noFinance⟩
#print axioms worker1_c239p1_rectorship_and_finance_office_duties_before_provision

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p1_vice_rector_only_need_condition
    (c : SeminaryStaffingCase) (seminary : c.seminaryAt c.seminary c.assessedAt) :
    SeminaryStaffingByCanon239p1 c .viceRector ↔ c.circumstancesCallForViceRectorAt c.seminary c.assessedAt :=
  ⟨fun h => h.2,fun need => ⟨seminary,need⟩⟩
#print axioms worker1_c239p1_vice_rector_only_need_condition

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p1_same_seminary_rector_presiding_duty_without_performance
    (c : SeminaryStaffingCase) (rector : CanonLaw.Ontology.PhysicalPersonId) (act : CanonLaw.Ontology.EventId)
    (seminary : c.seminaryAt c.seminary c.assessedAt) (holder : c.holdsSeminaryOfficeAt rector c.seminary .rector c.assessedAt)
    (noAct : Not (ActualSeminaryRectorPresidingByCanon239p1 c rector act)) :
    SeminaryRectorPresidingDutyByCanon239p1 c rector ∧ Not (ActualSeminaryRectorPresidingByCanon239p1 c rector act) :=
  ⟨⟨seminary,holder⟩,noAct⟩
#print axioms worker1_c239p1_same_seminary_rector_presiding_duty_without_performance

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p1_in_house_study_requires_teachers_without_automatic_delivery
    (c : SeminaryStaffingCase) (student : CanonLaw.Ontology.PhysicalPersonId)
    (seminary : c.seminaryAt c.seminary c.assessedAt)
    (inHouse : c.alumnusStudiesInSeminaryAt student c.seminary c.curriculum c.assessedAt)
    (undelivered : Not (SeminaryTeachingProvidedByCanon239p1 c)) :
    SeminaryTeachersDutyByCanon239p1 c ∧ Not (SeminaryTeachersDutyFulfilledByCanon239p1 c) :=
  ⟨⟨seminary,⟨student,inHouse⟩⟩,fun h => undelivered h.2⟩
#print axioms worker1_c239p1_in_house_study_requires_teachers_without_automatic_delivery

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p1_only_external_study_does_not_trigger_in_house_teachers
    (c : SeminaryStaffingCase) (student : CanonLaw.Ontology.PhysicalPersonId)
    (elsewhere : CanonLaw.Ontology.InstitutionId) (_distinct : elsewhere ≠ c.seminary)
    (_external : c.alumnusStudiesInSeminaryAt student elsewhere c.curriculum c.assessedAt)
    (noStudentsHere : ∀ person, Not (c.alumnusStudiesInSeminaryAt person c.seminary c.curriculum c.assessedAt)) :
    Not (SeminaryTeachersDutyByCanon239p1 c) := by
  intro h
  obtain ⟨person,here⟩ := h.2
  exact noStudentsHere person here
#print axioms worker1_c239p1_only_external_study_does_not_trigger_in_house_teachers

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p1_all_coordinated_disciplines_actual_teaching_fulfills
    (c : SeminaryStaffingCase) (duty : SeminaryTeachersDutyByCanon239p1 c)
    (planned : c.disciplinesConstituteProgramAt c.seminary c.curriculum c.disciplines c.assessedAt)
    (coordination : c.disciplinesCoordinatedAppropriatelyAt c.seminary c.curriculum c.disciplines c.assessedAt)
    (distinct : c.disciplines.Nodup) (plural : 2 <= c.disciplines.length)
    (delivered : ∀ discipline, discipline ∈ c.disciplines →
      ∃ (teacher : CanonLaw.Ontology.PhysicalPersonId) (act : CanonLaw.Ontology.EventId) (taughtAt : CanonLaw.Ontology.Instant), taughtAt.tick <= c.assessedAt.tick ∧ c.facts.facts.eventOccurred act taughtAt ∧
      c.teacherInDisciplineAt teacher c.seminary c.curriculum discipline taughtAt ∧
      c.taughtDisciplineAt act teacher c.seminary c.curriculum discipline taughtAt) :
    SeminaryTeachersDutyFulfilledByCanon239p1 c :=
  ⟨duty,⟨planned,coordination,distinct,plural,delivered⟩⟩
#print axioms worker1_c239p1_all_coordinated_disciplines_actual_teaching_fulfills

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p1_missing_coordination_or_one_another_discipline_blocks_full_delivery
    (c : SeminaryStaffingCase) (discipline : String) (covered : discipline ∈ c.disciplines)
    (missing : Not (c.disciplinesCoordinatedAppropriatelyAt c.seminary c.curriculum c.disciplines c.assessedAt) ∨
      Not (∃ (teacher : CanonLaw.Ontology.PhysicalPersonId) (act : CanonLaw.Ontology.EventId) (taughtAt : CanonLaw.Ontology.Instant), taughtAt.tick <= c.assessedAt.tick ∧ c.facts.facts.eventOccurred act taughtAt ∧
        c.teacherInDisciplineAt teacher c.seminary c.curriculum discipline taughtAt ∧
        c.taughtDisciplineAt act teacher c.seminary c.curriculum discipline taughtAt)) :
    Not (SeminaryTeachingProvidedByCanon239p1 c) :=
  fun h => missing.elim (fun no => no h.2.1) (fun no => no (h.2.2.2.2 discipline covered))
#print axioms worker1_c239p1_missing_coordination_or_one_another_discipline_blocks_full_delivery


-- CIC:239:p2@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p2_director_duty_before_actual_staffing
    (c : SeminarySpiritualDirectionCase) (seminary : c.seminaryAt c.seminary c.assessedAt)
    (notAvailable : Not (SpiritualDirectorProvidedByCanon239p2 c)) :
    SeminarySpiritualDirectionByCanon239p2 c ∧ Not (SpiritualDirectorDutyFulfilledByCanon239p2 c) :=
  ⟨seminary,fun h => notAvailable h.2⟩
#print axioms worker1_c239p2_director_duty_before_actual_staffing

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p2_one_available_same_seminary_director_satisfies_minimum
    (c : SeminarySpiritualDirectionCase) (director : CanonLaw.Ontology.PhysicalPersonId)
    (seminary : c.seminaryAt c.seminary c.assessedAt)
    (available : c.availableSpiritualDirectorAt director c.seminary c.assessedAt) :
    SpiritualDirectorDutyFulfilledByCanon239p2 c := ⟨seminary,⟨director,available⟩⟩
#print axioms worker1_c239p2_one_available_same_seminary_director_satisfies_minimum

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p2_freedom_without_actual_approach_or_current_director
    (c : SeminarySpiritualDirectionCase) (seminary : c.seminaryAt c.seminary c.assessedAt)
    (student : c.seminarianAt c.student c.seminary c.assessedAt)
    (alternative : c.isAlternativePriestForStudentAt c.alternatePriest c.student c.seminary c.assessedAt)
    (designation : QualifiedSpiritualDirectionDesignationByCanon239p2 c)
    (noApproach : Not (ActualSpiritualDirectionApproachByCanon239p2 c))
    (noDirector : Not (SpiritualDirectorProvidedByCanon239p2 c)) :
    StudentSpiritualDirectionFreedomByCanon239p2 c ∧ Not (ActualSpiritualDirectionApproachByCanon239p2 c) ∧
      Not (SpiritualDirectorDutyFulfilledByCanon239p2 c) :=
  ⟨⟨seminary,student,alternative,designation⟩,noApproach,fun h => noDirector h.2⟩
#print axioms worker1_c239p2_freedom_without_actual_approach_or_current_director

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p2_other_priest_actual_approach_not_same_program_freedom
    (c : SeminarySpiritualDirectionCase) (other : CanonLaw.Ontology.InstitutionId) (_distinct : other ≠ c.seminary)
    (_otherDesignation : c.spiritualDirectionDesignationOperativeAt c.designation c.alternatePriest other c.assessedAt)
    (missing : Not (c.spiritualDirectionDesignationOperativeAt c.designation c.alternatePriest c.seminary c.assessedAt))
    (actual : ActualSpiritualDirectionApproachByCanon239p2 c) :
    ActualSpiritualDirectionApproachByCanon239p2 c ∧ Not (StudentSpiritualDirectionFreedomByCanon239p2 c) :=
  ⟨actual,fun h => missing h.2.2.2.2.2.2.2.2⟩
#print axioms worker1_c239p2_other_priest_actual_approach_not_same_program_freedom

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p2_no_current_priest_or_actual_bishop_designation_no_specific_route
    (c : SeminarySpiritualDirectionCase)
    (missing : Not (c.priestAt c.alternatePriest c.assessedAt) ∨ Not (c.facts.facts.eventOccurred c.designation c.designatedAt)) :
    Not (QualifiedSpiritualDirectionDesignationByCanon239p2 c) :=
  fun h => missing.elim (fun no => no h.2.2.2.1) (fun no => no h.2.1)
#print axioms worker1_c239p2_no_current_priest_or_actual_bishop_designation_no_specific_route

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p2_other_student_alternative_role_not_freedom_for_this_student
    (c : SeminarySpiritualDirectionCase) (other : CanonLaw.Ontology.PhysicalPersonId)
    (_distinct : other ≠ c.student)
    (_otherRole : c.isAlternativePriestForStudentAt c.alternatePriest other c.seminary c.assessedAt)
    (missing : Not (c.isAlternativePriestForStudentAt c.alternatePriest c.student c.seminary c.assessedAt)) :
    Not (StudentSpiritualDirectionFreedomByCanon239p2 c) := fun h => missing h.2.2.1
#print axioms worker1_c239p2_other_student_alternative_role_not_freedom_for_this_student


-- CIC:239:p3@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p3_statute_duty_before_actual_provision
    (c : SeminaryParticipationCase) (sem : c.seminaryAt c.seminary c.assessedAt)
    (absent : Not (SeminaryParticipationStatutesFulfilledByCanon239p3 c)) :
    SeminaryParticipationByCanon239p3 c ∧ Not (SeminaryParticipationStatutesFulfilledByCanon239p3 c) := ⟨sem,absent⟩
#print axioms worker1_c239p3_statute_duty_before_actual_provision

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p3_all_three_roles_with_distinct_methods
    (c : SeminaryParticipationCase) (sem : c.seminaryAt c.seminary c.assessedAt)
    (moderator teacher student : String)
    (m : SeminaryParticipationMethodByCanon239p3 c .otherModerator moderator .maintainingDiscipline)
    (t : SeminaryParticipationMethodByCanon239p3 c .teacher teacher .maintainingDiscipline)
    (s : SeminaryParticipationMethodByCanon239p3 c .student student .maintainingDiscipline)
    (mDisc : c.methodEmphasizesDisciplineAt c.seminary c.statutes moderator c.assessedAt)
    (tDisc : c.methodEmphasizesDisciplineAt c.seminary c.statutes teacher c.assessedAt)
    (sDisc : c.methodEmphasizesDisciplineAt c.seminary c.statutes student c.assessedAt) :
    SeminaryParticipationStatutesFulfilledByCanon239p3 c := by
  refine ⟨sem,?_⟩
  intro role
  cases role
  · exact ⟨moderator,m,mDisc⟩
  · exact ⟨teacher,t,tDisc⟩
  · exact ⟨student,s,sDisc⟩
#print axioms worker1_c239p3_all_three_roles_with_distinct_methods

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p3_missing_student_channel_blocks_fulfillment
    (c : SeminaryParticipationCase) (missing : ∀ method, Not (SeminaryParticipationMethodByCanon239p3 c .student method .maintainingDiscipline)) :
    Not (SeminaryParticipationStatutesFulfilledByCanon239p3 c) := by
  intro h
  obtain ⟨method,route,_emphasis⟩ := h.2 .student
  exact missing method route
#print axioms worker1_c239p3_missing_student_channel_blocks_fulfillment

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p3_discipline_emphasis_not_automatic_from_general_channel
    (c : SeminaryParticipationCase) (role : SeminaryParticipationRole)
    (missing : ∀ method, Not (c.methodEmphasizesDisciplineAt c.seminary c.statutes method c.assessedAt)) :
    Not (SeminaryParticipationStatutesFulfilledByCanon239p3 c) := by
  intro h
  obtain ⟨method,_route,emphasis⟩ := h.2 role
  exact missing method emphasis
#print axioms worker1_c239p3_discipline_emphasis_not_automatic_from_general_channel

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p3_other_rector_care_matter_can_have_route_without_actual_act
    (c : SeminaryParticipationCase) (student : CanonLaw.Ontology.PhysicalPersonId)
    (act : CanonLaw.Ontology.EventId) (method matter : String)
    (scope : SeminaryParticipationMethodByCanon239p3 c .student method (.otherRectorCare matter))
    (rector : c.rectorOfSeminaryAt c.rector c.seminary c.assessedAt)
    (actualStudent : c.participantInSeminaryRoleAt student c.seminary .student c.assessedAt)
    (care : c.matterWithinRectorCareAt c.rector c.seminary (.otherRectorCare matter) c.assessedAt)
    (unperformed : Not (ActualSeminaryParticipationByCanon239p3 c student act method (.otherRectorCare matter))) :
    SeminaryParticipationRouteByCanon239p3 c student .student method (.otherRectorCare matter) ∧
    Not (ActualSeminaryParticipationByCanon239p3 c student act method (.otherRectorCare matter)) :=
  ⟨⟨scope,rector,actualStudent,care⟩,unperformed⟩
#print axioms worker1_c239p3_other_rector_care_matter_can_have_route_without_actual_act

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c239p3_actual_participation_without_operative_statutes_not_route
    (c : SeminaryParticipationCase) (person : CanonLaw.Ontology.PhysicalPersonId)
    (act : CanonLaw.Ontology.EventId) (role : SeminaryParticipationRole) (method : String) (matter : SeminaryParticipationMatter)
    (actual : ActualSeminaryParticipationByCanon239p3 c person act method matter)
    (inoperative : Not (c.operativeSeminaryStatutesAt c.seminary c.statutes c.assessedAt)) :
    ActualSeminaryParticipationByCanon239p3 c person act method matter ∧
    Not (SeminaryParticipationRouteByCanon239p3 c person role method matter) :=
  ⟨actual,fun h => inoperative h.1.1⟩
#print axioms worker1_c239p3_actual_participation_without_operative_statutes_not_route


-- CIC:240:p1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p1_visiting_duty_survives_empty_visits
    (c : SeminaryConfessorAccessCase) (sem : c.seminaryAt c.seminary c.assessedAt) (empty : c.visits = []) :
    RegularVisitingConfessorsDutyByCanon240p1 c ∧ Not (RegularVisitingConfessorsProvidedByCanon240p1 c) :=
  ⟨sem,fun h => h.1 empty⟩
#print axioms worker1_c240p1_visiting_duty_survives_empty_visits

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p1_regular_other_actual_visits_provide_scope
    (c : SeminaryConfessorAccessCase) (nonempty : c.visits ≠ [])
    (regular : c.regularVisitsForSeminaryAt c.seminary c.visits c.assessedAt)
    (actual : ∀ visit, visit ∈ c.visits → visit.visitedAt.tick <= c.assessedAt.tick ∧
      c.facts.facts.eventOccurred visit.event visit.visitedAt ∧
      c.visitingNonordinaryConfessorAt visit.confessor c.seminary visit.visitedAt ∧
      c.visitedSeminaryForConfessions visit.event visit.confessor c.seminary visit.visitedAt) :
    RegularVisitingConfessorsProvidedByCanon240p1 c := ⟨nonempty,regular,actual⟩
#print axioms worker1_c240p1_regular_other_actual_visits_provide_scope

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p1_one_wrong_or_ordinary_visitor_cannot_count
    (c : SeminaryConfessorAccessCase) (visit : SeminaryConfessorVisit) (included : visit ∈ c.visits)
    (notNonordinary : Not (c.visitingNonordinaryConfessorAt visit.confessor c.seminary visit.visitedAt)) :
    Not (RegularVisitingConfessorsProvidedByCanon240p1 c) := fun h => notNonordinary (h.2.2 visit included).2.2.1
#print axioms worker1_c240p1_one_wrong_or_ordinary_visitor_cannot_count

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p1_both_locations_same_choice_under_discipline
    (c : SeminaryConfessorAccessCase) (freedom : ConfessorAccessByCanon240p1 c)
    (inside : c.confessorAtLocation c.confessor c.seminary .insideSeminary c.assessedAt)
    (outside : c.confessorAtLocation c.confessor c.seminary .outsideSeminary c.assessedAt)
    (insideDiscipline : c.approachRespectsSeminaryDisciplineAt c.student c.seminary .insideSeminary c.assessedAt)
    (outsideDiscipline : c.approachRespectsSeminaryDisciplineAt c.student c.seminary .outsideSeminary c.assessedAt) :
    DisciplineCompliantConfessorApproachByCanon240p1 {c with location := .insideSeminary} ∧
    DisciplineCompliantConfessorApproachByCanon240p1 {c with location := .outsideSeminary} :=
  ⟨⟨freedom,inside,insideDiscipline⟩,⟨freedom,outside,outsideDiscipline⟩⟩
#print axioms worker1_c240p1_both_locations_same_choice_under_discipline

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p1_discipline_violation_not_compliant_exercise_choice_stays
    (c : SeminaryConfessorAccessCase) (freedom : ConfessorAccessByCanon240p1 c)
    (notCompliant : Not (c.approachRespectsSeminaryDisciplineAt c.student c.seminary c.location c.assessedAt))
    (noActual : Not (ActualConfessorApproachByCanon240p1 c)) :
    ConfessorAccessByCanon240p1 c ∧ Not (DisciplineCompliantConfessorApproachByCanon240p1 c) ∧
      Not (ActualConfessorApproachByCanon240p1 c) := ⟨freedom,fun h => notCompliant h.2.2,noActual⟩
#print axioms worker1_c240p1_discipline_violation_not_compliant_exercise_choice_stays

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p1_actual_approach_does_not_supply_confessor_qualification
    (c : SeminaryConfessorAccessCase) (actual : ActualConfessorApproachByCanon240p1 c)
    (notQualified : Not (c.qualifiedConfessorForPenitentAt c.confessor c.student c.assessedAt)) :
    ActualConfessorApproachByCanon240p1 c ∧ Not (ConfessorAccessByCanon240p1 c) :=
  ⟨actual,fun h => notQualified h.2.2⟩
#print axioms worker1_c240p1_actual_approach_does_not_supply_confessor_qualification


-- CIC:240:p2@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p2_both_protected_roles_for_both_decision_kinds
    (c : SeminaryDecisionNonconsultationCase)
    (student : c.seminaryStudentAt c.student c.seminary c.assessedAt)
    (admit : c.decisionConsideredForStudentAt c.decision .admissionToOrders c.student c.seminary c.assessedAt)
    (dismiss : c.decisionConsideredForStudentAt c.decision .dismissalFromSeminary c.student c.seminary c.assessedAt)
    (spirit : c.protectedAdviserForDecisionAt c.adviser .spiritualDirector c.decision c.student c.seminary c.assessedAt)
    (confessor : c.protectedAdviserForDecisionAt c.adviser .confessor c.decision c.student c.seminary c.assessedAt) :
    ConfessorNonconsultationByCanon240p2 {c with decisionKind := .admissionToOrders, protectedRole := .spiritualDirector} ∧
    ConfessorNonconsultationByCanon240p2 {c with decisionKind := .admissionToOrders, protectedRole := .confessor} ∧
    ConfessorNonconsultationByCanon240p2 {c with decisionKind := .dismissalFromSeminary, protectedRole := .spiritualDirector} ∧
    ConfessorNonconsultationByCanon240p2 {c with decisionKind := .dismissalFromSeminary, protectedRole := .confessor} :=
  ⟨⟨student,admit,Or.inl rfl,spirit⟩,⟨student,admit,Or.inl rfl,confessor⟩,
   ⟨student,dismiss,Or.inr rfl,spirit⟩,⟨student,dismiss,Or.inr rfl,confessor⟩⟩
#print axioms worker1_c240p2_both_protected_roles_for_both_decision_kinds

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p2_prohibition_with_no_actual_violation
    (c : SeminaryDecisionNonconsultationCase) (prohibited : ConfessorNonconsultationByCanon240p2 c)
    (noRequest : Not (ActualProtectedOpinionRequestedByCanon240p2 c)) :
    ConfessorNonconsultationByCanon240p2 c ∧ Not (ProtectedOpinionConsultationViolationByCanon240p2 c) :=
  ⟨prohibited,fun h => noRequest h.2⟩
#print axioms worker1_c240p2_prohibition_with_no_actual_violation

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p2_actual_request_violates_even_without_final_decision
    (c : SeminaryDecisionNonconsultationCase) (prohibited : ConfessorNonconsultationByCanon240p2 c)
    (actual : ActualProtectedOpinionRequestedByCanon240p2 c)
    (_noFinal : Not (c.facts.facts.eventOccurred c.decision c.assessedAt)) :
    ProtectedOpinionConsultationViolationByCanon240p2 c := ⟨prohibited,actual⟩
#print axioms worker1_c240p2_actual_request_violates_even_without_final_decision

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p2_other_decision_kind_not_this_prohibition
    (c : SeminaryDecisionNonconsultationCase) (other : c.decisionKind = .otherMatter) :
    Not (ConfessorNonconsultationByCanon240p2 c) := by
  intro h
  have kind := h.2.2.1
  simp [other] at kind
#print axioms worker1_c240p2_other_decision_kind_not_this_prohibition

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c240p2_other_candidate_opinion_request_not_same_violation
    (c : SeminaryDecisionNonconsultationCase) (other : CanonLaw.Ontology.PhysicalPersonId) (_distinct : other ≠ c.student)
    (_otherRequest : c.soughtOpinionForDecisionAt c.request c.requester c.adviser c.protectedRole c.decision other c.seminary c.assessedAt)
    (noSame : Not (c.soughtOpinionForDecisionAt c.request c.requester c.adviser c.protectedRole c.decision c.student c.seminary c.assessedAt)) :
    Not (ProtectedOpinionConsultationViolationByCanon240p2 c) := fun h => noSame h.2.2
#print axioms worker1_c240p2_other_candidate_opinion_request_not_same_violation


-- CIC:241:p1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p1_gate_without_actual_admission
    (c : MajorSeminaryAdmissionCase) (gate : AdmissionByCanon241p1 c)
    (notAdmitted : Not (ActualMajorSeminaryAdmissionByCanon241p1 c)) :
    AdmissionByCanon241p1 c ∧ Not (ActualAdmissionMeetsCanon241p1Gate c) := ⟨gate,fun h => notAdmitted h.2⟩
#print axioms worker1_c241p1_gate_without_actual_admission

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p1_any_one_missing_consideration_blocks_gate
    (c : MajorSeminaryAdmissionCase) (factor : SeminaryAdmissionConsideration)
    (missing : Not (c.consideredCandidateFactor c.judgment c.bishop c.seminary c.candidate factor c.judgmentAt)) :
    Not (AdmissionByCanon241p1 c) := fun h => missing (seminary_admission_considers_all_stated_qualifications c h factor)
#print axioms worker1_c241p1_any_one_missing_consideration_blocks_gate

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p1_all_factors_without_affirmative_fit_no_gate
    (c : MajorSeminaryAdmissionCase) (considered : ConsideredMajorSeminaryAdmissionFactorsByCanon241p1 c)
    (missing : Not (c.judgedFitForPermanentSacredMinistry c.judgment c.bishop c.seminary c.candidate c.judgmentAt)) :
    ConsideredMajorSeminaryAdmissionFactorsByCanon241p1 c ∧ Not (AdmissionByCanon241p1 c) :=
  ⟨considered,fun h => missing h.2.2.2.2.2.2.2.1⟩
#print axioms worker1_c241p1_all_factors_without_affirmative_fit_no_gate

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p1_other_candidate_judgment_and_actual_admission_not_enough
    (c : MajorSeminaryAdmissionCase) (other : CanonLaw.Ontology.PhysicalPersonId) (_distinct : other ≠ c.candidate)
    (_otherOperative : c.judgmentOperativeAt c.judgment other c.seminary c.admissionAt)
    (missing : Not (c.judgmentOperativeAt c.judgment c.candidate c.seminary c.admissionAt))
    (actual : ActualMajorSeminaryAdmissionByCanon241p1 c) :
    ActualMajorSeminaryAdmissionByCanon241p1 c ∧ Not (ActualAdmissionMeetsCanon241p1Gate c) :=
  ⟨actual,fun h => missing h.1.2.2.2.2.2.2.2.2⟩
#print axioms worker1_c241p1_other_candidate_judgment_and_actual_admission_not_enough

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p1_unqualified_bishop_blocks_approval_route
    (c : MajorSeminaryAdmissionCase)
    (missing : Not (c.competentDiocesanBishopForAdmissionAt c.bishop c.diocese c.seminary c.candidate c.admissionAt)) :
    Not (AdmissionByCanon241p1 c) := fun h => missing h.2.2.1
#print axioms worker1_c241p1_unqualified_bishop_blocks_approval_route


-- CIC:241:p2@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p2_duty_with_missing_confirmation_before_acceptance
    (c : SeminaryAdmissionDocumentCase) (duty : SeminaryAdmissionDocumentsDutyByCanon241p2 c)
    (missing : Not (AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c .confirmation)) :
    SeminaryAdmissionDocumentsDutyByCanon241p2 c ∧ Not (AdmissionDocumentsByCanon241p2 c) :=
  ⟨duty,fun h => missing h.2.2.1⟩
#print axioms worker1_c241p2_duty_with_missing_confirmation_before_acceptance

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p2_document_times_strict_and_candidate_scoped
    (c : SeminaryAdmissionDocumentCase) (kind : SeminaryAdmissionDocumentKind) :
    (AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c kind ↔
      ∃ (doc : String) (act : CanonLaw.Ontology.EventId) (atTime : CanonLaw.Ontology.Instant),
        atTime.tick < c.admission.admissionAt.tick ∧ c.admission.facts.facts.eventOccurred act atTime ∧
        c.evidenceDocumentForCandidate doc kind c.admission.candidate atTime ∧
        c.presentedDocumentToSeminary act c.admission.candidate doc c.admission.seminary atTime) := Iff.rfl
#print axioms worker1_c241p2_document_times_strict_and_candidate_scoped

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p2_no_presented_document_if_only_acceptance_time
    (c : SeminaryAdmissionDocumentCase) (kind : SeminaryAdmissionDocumentKind)
    (onlyAt : ∀ doc act atTime, c.presentedDocumentToSeminary act c.admission.candidate doc c.admission.seminary atTime →
      atTime = c.admission.admissionAt) : Not (AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c kind) := by
  intro h
  obtain ⟨d,act,t,before,_actual,_evid,presented⟩ := h
  rw [onlyAt d act t presented] at before
  exact Nat.lt_irrefl _ before
#print axioms worker1_c241p2_no_presented_document_if_only_acceptance_time

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p2_program_requirements_not_vacuous_on_incomplete_review
    (c : SeminaryAdmissionDocumentCase)
    (unreviewed : Not (c.programDocumentRequirementsReviewedAt c.program c.admission.candidate c.admission.seminary c.admission.admissionAt)) :
    Not (FormationProgramDocumentsByCanon241p2 c) := fun h => unreviewed h.2.1
#print axioms worker1_c241p2_program_requirements_not_vacuous_on_incomplete_review

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p2_both_sacramental_and_additional_documents_meet_document_gate
    (c : SeminaryAdmissionDocumentCase) (duty : SeminaryAdmissionDocumentsDutyByCanon241p2 c)
    (baptism : AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c .baptism)
    (confirmation : AdmissionDocumentPresentedBeforeAcceptanceByCanon241p2 c .confirmation)
    (required : FormationProgramDocumentsByCanon241p2 c) : AdmissionDocumentsByCanon241p2 c :=
  ⟨duty,baptism,confirmation,required⟩
#print axioms worker1_c241p2_both_sacramental_and_additional_documents_meet_document_gate


-- CIC:241:p3@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p3_dismissal_without_testimony_keeps_requirement
    (c : SeminaryPriorDismissalCase) (required : PriorDismissalTestimonyByCanon241p3 c)
    (missing : Not (ActualPriorSuperiorTestimonyByCanon241p3 c)) :
    PriorDismissalTestimonyByCanon241p3 c ∧ Not (PriorDismissalTestimonyRequirementFulfilledByCanon241p3 c) :=
  ⟨required, fun h => missing h.2⟩
#print axioms worker1_c241p3_dismissal_without_testimony_keeps_requirement

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p3_same_institution_does_not_trigger
    (c : SeminaryPriorDismissalCase) (same : c.priorInstitution = c.admission.seminary) :
    Not (PriorDismissalTestimonyByCanon241p3 c) := fun h => h.2.2.1 same
#print axioms worker1_c241p3_same_institution_does_not_trigger

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p3_no_trigger_from_voluntary_departure_alone
    (c : SeminaryPriorDismissalCase) (withoutDismissal : Not
      (c.candidateDismissedByPriorInstitution c.dismissal c.admission.candidate c.priorInstitution c.dismissedAt)) :
    Not (PriorDismissalTestimonyByCanon241p3 c) := fun h => withoutDismissal h.2.2.2.2.2.2
#print axioms worker1_c241p3_no_trigger_from_voluntary_departure_alone

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p3_late_testimony_cannot_satisfy
    (c : SeminaryPriorDismissalCase) (late : c.admission.admissionAt.tick < c.testimonyAt.tick) :
    Not (ActualPriorSuperiorTestimonyByCanon241p3 c) := fun h => Nat.not_lt_of_ge h.2.1 late
#print axioms worker1_c241p3_late_testimony_cannot_satisfy

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p3_generic_testimony_without_reason_insufficient
    (c : SeminaryPriorDismissalCase) (unmatched : Not
      (c.testimonyCoversReasonForDeparture c.testimony c.superior c.admission.candidate
        c.priorInstitution c.dismissal c.subject c.testimonyAt)) :
    Not (ActualPriorSuperiorTestimonyByCanon241p3 c) := fun h => unmatched h.2.2.2.2.1
#print axioms worker1_c241p3_generic_testimony_without_reason_insufficient

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c241p3_religious_institute_departure_reason_can_satisfy
    (c : SeminaryPriorDismissalCase) (_kind : c.priorKind = .religiousInstitute)
    (_reason : c.subject = .causeOfDeparture)
    (required : PriorDismissalTestimonyByCanon241p3 c)
    (afterDismissal : c.dismissedAt.tick <= c.testimonyAt.tick)
    (availableBy : c.testimonyAt.tick <= c.admission.admissionAt.tick)
    (actual : c.admission.facts.facts.eventOccurred c.testimony c.testimonyAt)
    (superior : c.respectiveSuperiorAt c.superior c.priorInstitution c.testimonyAt)
    (reason : c.testimonyCoversReasonForDeparture c.testimony c.superior c.admission.candidate
      c.priorInstitution c.dismissal c.subject c.testimonyAt)
    (available : c.testimonyAvailableForAdmissionDecision c.testimony c.admission.admission
      c.admission.candidate c.admission.seminary c.admission.admissionAt) :
    PriorDismissalTestimonyRequirementFulfilledByCanon241p3 c :=
  ⟨required, afterDismissal, availableBy, actual, superior, reason, available⟩
#print axioms worker1_c241p3_religious_institute_departure_reason_can_satisfy


-- CIC:242:p1@CIC:242:p1:competentias_2022

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_2022_initial_duty_without_performance
    (c : NationalFormationProgramCase) (initial : c.action = .establishment)
    (nation : c.concernedNationAt c.nation c.assessmentAt)
    (competence : c.competentConferenceForNationAt c.conference c.nation c.assessmentAt)
    (missing : Not (ActualNationalFormationProgramActionByCanon242p1 c)) :
    NationalFormationProgramDutyByCanon242p1 c ∧ Not (FormationProgramByCanon242p1Revised2022 c) := by
  refine ⟨⟨nation, competence, ?_⟩, fun h => missing h.2.1⟩
  rw [initial]
  trivial
#print axioms worker1_c242p1_2022_initial_duty_without_performance

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_2022_adaptation_and_same_version_confirmation
    (c : NationalFormationProgramCase) (prior : String) (adapting : c.action = .adaptation prior)
    (nation : c.concernedNationAt c.nation c.assessmentAt)
    (competence : c.competentConferenceForNationAt c.conference c.nation c.assessmentAt)
    (operative : c.operativeProgramVersionForNationAt c.program prior c.nation c.assessmentAt)
    (circumstances : c.newCircumstancesForProgramAt c.program prior c.nation c.assessmentAt)
    (enacted : ActualNationalFormationProgramActionByCanon242p1 c)
    (confirmed : ActualHolySeeProgramInterventionByCanon242p1 c .confirmation) :
    FormationProgramByCanon242p1Revised2022 c := by
  refine ⟨⟨nation, competence, ?_⟩, enacted, confirmed⟩
  rw [adapting]
  exact ⟨operative, circumstances⟩
#print axioms worker1_c242p1_2022_adaptation_and_same_version_confirmation

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_2022_confirmation_cannot_substitute_for_local_enactment
    (c : NationalFormationProgramCase) (confirmed : ActualHolySeeProgramInterventionByCanon242p1 c .confirmation)
    (missing : Not (ActualNationalFormationProgramActionByCanon242p1 c)) :
    ActualHolySeeProgramInterventionByCanon242p1 c .confirmation ∧
    Not (FormationProgramByCanon242p1Revised2022 c) := ⟨confirmed, fun h => missing h.2.1⟩
#print axioms worker1_c242p1_2022_confirmation_cannot_substitute_for_local_enactment

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_2022_another_version_confirmation_cannot_satisfy
    (c : NationalFormationProgramCase) (other : String) (distinct : c.version ≠ other)
    (onlyOther : ∀ version, c.holySeeIntervenedForProgram c.intervention c.holySee c.nation
      c.program version c.action .confirmation c.intervenedAt → version = other) :
    Not (FormationProgramByCanon242p1Revised2022 c) :=
  fun h => distinct (onlyOther c.version h.2.2.2.2.2)
#print axioms worker1_c242p1_2022_another_version_confirmation_cannot_satisfy

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_2022_establishment_confirmation_does_not_cover_adaptation
    (c : NationalFormationProgramCase) (prior : String) (adapting : c.action = .adaptation prior)
    (onlyInitial : ∀ action, c.holySeeIntervenedForProgram c.intervention c.holySee c.nation
      c.program c.version action .confirmation c.intervenedAt → action = .establishment) :
    Not (FormationProgramByCanon242p1Revised2022 c) := by
  intro h
  have contradiction := onlyInitial _ h.2.2.2.2.2
  rw [adapting] at contradiction
  cases contradiction
#print axioms worker1_c242p1_2022_establishment_confirmation_does_not_cover_adaptation

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_2022_same_instant_confirmation_in_scope
    (c : NationalFormationProgramCase) (same : c.intervenedAt = c.assessmentAt)
    (actual : c.facts.facts.eventOccurred c.intervention c.intervenedAt)
    (see : c.holySeeAt c.holySee c.intervenedAt)
    (matched : c.holySeeIntervenedForProgram c.intervention c.holySee c.nation c.program
      c.version c.action .confirmation c.intervenedAt) :
    ActualHolySeeProgramInterventionByCanon242p1 c .confirmation := by
  refine ⟨?_, actual, see, matched⟩
  rw [same]
  exact Nat.le_refl _
#print axioms worker1_c242p1_2022_same_instant_confirmation_in_scope

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_2022_approval_alone_cannot_satisfy
    (c : NationalFormationProgramCase) (approval : ActualHolySeeProgramInterventionByCanon242p1 c .approval)
    (noConfirmation : Not (ActualHolySeeProgramInterventionByCanon242p1 c .confirmation)) :
    ActualHolySeeProgramInterventionByCanon242p1 c .approval ∧
    Not (FormationProgramByCanon242p1Revised2022 c) :=
  ⟨approval, fun h => noConfirmation h.2.2⟩
#print axioms worker1_c242p1_2022_approval_alone_cannot_satisfy


-- CIC:242:p1@archive-be259afe3e25

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_archive_same_program_approval_can_satisfy
    (c : NationalFormationProgramCase) (duty : NationalFormationProgramDutyByCanon242p1 c)
    (enacted : ActualNationalFormationProgramActionByCanon242p1 c)
    (approved : ActualHolySeeProgramInterventionByCanon242p1 c .approval) :
    FormationProgramByCanon242p1Archive c := ⟨duty, enacted, approved⟩
#print axioms worker1_c242p1_archive_same_program_approval_can_satisfy

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_archive_confirmation_cannot_replace_approval
    (c : NationalFormationProgramCase) (confirmed : FormationProgramByCanon242p1Revised2022 c)
    (noApproval : Not (ActualHolySeeProgramInterventionByCanon242p1 c .approval)) :
    FormationProgramByCanon242p1Revised2022 c ∧ Not (FormationProgramByCanon242p1Archive c) :=
  ⟨confirmed, fun h => noApproval h.2.2⟩
#print axioms worker1_c242p1_archive_confirmation_cannot_replace_approval

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_archive_adaptation_duty_when_approval_missing
    (c : NationalFormationProgramCase) (prior : String) (adapting : c.action = .adaptation prior)
    (nation : c.concernedNationAt c.nation c.assessmentAt)
    (competence : c.competentConferenceForNationAt c.conference c.nation c.assessmentAt)
    (operative : c.operativeProgramVersionForNationAt c.program prior c.nation c.assessmentAt)
    (circumstances : c.newCircumstancesForProgramAt c.program prior c.nation c.assessmentAt)
    (missing : Not (ActualHolySeeProgramInterventionByCanon242p1 c .approval)) :
    NationalFormationProgramDutyByCanon242p1 c ∧ Not (FormationProgramByCanon242p1Archive c) := by
  refine ⟨⟨nation, competence, ?_⟩, fun h => missing h.2.2⟩
  rw [adapting]
  exact ⟨operative, circumstances⟩
#print axioms worker1_c242p1_archive_adaptation_duty_when_approval_missing

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_archive_pastoral_adaptation_required
    (c : NationalFormationProgramCase)
    (unadapted : Not (c.satisfiesRegionalOrProvincialPastoralAdaptation c.program c.version c.nation c.actedAt)) :
    Not (FormationProgramByCanon242p1Archive c) :=
  fun h => unadapted h.2.1.2.2.2.2.2.2.2.2
#print axioms worker1_c242p1_archive_pastoral_adaptation_required

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_archive_future_approval_cannot_satisfy
    (c : NationalFormationProgramCase) (future : c.assessmentAt.tick < c.intervenedAt.tick) :
    Not (FormationProgramByCanon242p1Archive c) :=
  fun h => Nat.not_lt_of_ge h.2.2.1 future
#print axioms worker1_c242p1_archive_future_approval_cannot_satisfy

open CanonLaw.Stage4.SeminaryFormation in
theorem worker1_c242p1_archive_initial_approval_does_not_cover_adaptation
    (c : NationalFormationProgramCase) (prior : String) (adapting : c.action = .adaptation prior)
    (initialOnly : ∀ action, c.holySeeIntervenedForProgram c.intervention c.holySee c.nation
      c.program c.version action .approval c.intervenedAt → action = .establishment) :
    Not (FormationProgramByCanon242p1Archive c) := by
  intro h
  have contradiction := initialOnly _ h.2.2.2.2.2
  rw [adapting] at contradiction
  cases contradiction
#print axioms worker1_c242p1_archive_initial_approval_does_not_cover_adaptation
