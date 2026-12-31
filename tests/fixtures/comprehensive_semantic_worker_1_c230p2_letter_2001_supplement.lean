import CanonLaw.Stage4.FaithfulRights

/-! Source-relative regression cases for the 27 July 2001 application letter.
The frozen primary c.230 §2 receipt and its 1992/1994 fixtures are preserved. -/

open CanonLaw.Ontology
open CanonLaw.Stage4.FaithfulRights

theorem worker1_c230p2_2001_reviewed_matching_authorization_can_meet_limits
    (c : FemaleAltarServiceAuthorizationCase) (candidate : TemporaryLiturgicalCase)
    (permission : AltarServicePermissionByAuthenticInterpretation230p2 candidate)
    (female : candidate.candidateSex = .female)
    (decision : candidate.bishopDecision = c.authorization)
    (issuedAt : candidate.bishopDecisionAt = c.issuedAt)
    (bishop : candidate.bishop = c.bishop) (diocese : candidate.diocese = c.diocese)
    (time : candidate.role.baptismalPerson.assessedAt = c.assessedAt)
    (scope : LimitsApplyByAltarServiceLetter2001 c)
    (reviewed : c.authorizationContentsReviewedAt c.authorization c.diocese c.assessedAt)
    (noCompulsion : ∀ priest, c.priestOfDioceseAt priest c.diocese c.assessedAt →
      ¬ c.authorizationRequiresFemaleServers c.authorization priest c.diocese c.assessedAt)
    (noExclusion : ∀ group, ¬ c.authorizationExcludesFromAltarService
      c.authorization c.diocese group c.assessedAt) :
    FemaleAltarServiceMeetsLetter2001Limits c candidate :=
  ⟨permission, female, decision, issuedAt, bishop, diocese, time,
    ⟨scope, reviewed, noCompulsion, noExclusion⟩⟩
#print axioms worker1_c230p2_2001_reviewed_matching_authorization_can_meet_limits

theorem worker1_c230p2_2001_local_priest_compulsion_violates_limit
    (c : FemaleAltarServiceAuthorizationCase) (priest : PhysicalPersonId)
    (scope : LimitsApplyByAltarServiceLetter2001 c)
    (member : c.priestOfDioceseAt priest c.diocese c.assessedAt)
    (required : c.authorizationRequiresFemaleServers c.authorization priest c.diocese c.assessedAt) :
    CompulsionProhibitedByAltarServiceLetter2001 c priest ∧
      ¬ AuthorizationMeetsAltarServiceLetter2001Limits c :=
  ⟨⟨scope, member⟩, fun h => h.2.2.1 priest member required⟩
#print axioms worker1_c230p2_2001_local_priest_compulsion_violates_limit

theorem worker1_c230p2_2001_men_or_boys_exclusion_separately_violates_limit
    (c : FemaleAltarServiceAuthorizationCase) (scope : LimitsApplyByAltarServiceLetter2001 c)
    (excluded : c.authorizationExcludesFromAltarService c.authorization c.diocese .men c.assessedAt ∨
      c.authorizationExcludesFromAltarService c.authorization c.diocese .boys c.assessedAt) :
    ExclusionProhibitedByAltarServiceLetter2001 c .men ∧
      ExclusionProhibitedByAltarServiceLetter2001 c .boys ∧
      ¬ AuthorizationMeetsAltarServiceLetter2001Limits c :=
  ⟨scope, scope, fun h => excluded.elim (h.2.2.2 .men) (h.2.2.2 .boys)⟩
#print axioms worker1_c230p2_2001_men_or_boys_exclusion_separately_violates_limit

theorem worker1_c230p2_2001_other_diocese_priest_outside_this_compulsion_predicate
    (c : FemaleAltarServiceAuthorizationCase) (priest : PhysicalPersonId) (other : InstitutionId)
    (localScope : LimitsApplyByAltarServiceLetter2001 c)
    (_other : c.priestOfDioceseAt priest other c.assessedAt)
    (notLocal : ¬ c.priestOfDioceseAt priest c.diocese c.assessedAt) :
    LimitsApplyByAltarServiceLetter2001 c ∧
      ¬ CompulsionProhibitedByAltarServiceLetter2001 c priest :=
  ⟨localScope, fun h => notLocal h.2⟩
#print axioms worker1_c230p2_2001_other_diocese_priest_outside_this_compulsion_predicate

theorem worker1_c230p2_2001_other_authorization_cannot_satisfy_candidate_gate
    (c : FemaleAltarServiceAuthorizationCase) (candidate : TemporaryLiturgicalCase)
    (permission : AltarServicePermissionByAuthenticInterpretation230p2 candidate)
    (_reviewedPolicy : AuthorizationMeetsAltarServiceLetter2001Limits c)
    (different : candidate.bishopDecision ≠ c.authorization) :
    AltarServicePermissionByAuthenticInterpretation230p2 candidate ∧
      ¬ FemaleAltarServiceMeetsLetter2001Limits c candidate :=
  ⟨permission, fun h => different h.2.2.1⟩
#print axioms worker1_c230p2_2001_other_authorization_cannot_satisfy_candidate_gate

theorem worker1_c230p2_2001_unreviewed_policy_does_not_discharge_limits
    (c : FemaleAltarServiceAuthorizationCase)
    (scope : LimitsApplyByAltarServiceLetter2001 c)
    (notReviewed : ¬ c.authorizationContentsReviewedAt c.authorization c.diocese c.assessedAt) :
    ExclusionProhibitedByAltarServiceLetter2001 c .boys ∧
      ¬ AuthorizationMeetsAltarServiceLetter2001Limits c :=
  ⟨scope, fun h => notReviewed h.2.1⟩
#print axioms worker1_c230p2_2001_unreviewed_policy_does_not_discharge_limits

theorem worker1_c230p2_2001_future_or_unissued_decision_cannot_trigger
    (c : FemaleAltarServiceAuthorizationCase)
    (unissued : c.assessedAt.tick < c.issuedAt.tick ∨
      ¬ c.facts.facts.eventOccurred c.authorization c.issuedAt) :
    ¬ LimitsApplyByAltarServiceLetter2001 c := by
  intro h
  exact unissued.elim (Nat.not_lt_of_ge h.1) (fun absent => absent h.2.1)
#print axioms worker1_c230p2_2001_future_or_unissued_decision_cannot_trigger

theorem worker1_c230p2_2001_qualified_application_separate_from_1992_permission
    (c : FemaleAltarServiceAuthorizationCase) (candidate : TemporaryLiturgicalCase)
    (permission : AltarServicePermissionByAuthenticInterpretation230p2 candidate)
    (noScope : ¬ c.letterApplicationEstablishedAt c.authorization c.diocese c.assessedAt) :
    AltarServicePermissionByAuthenticInterpretation230p2 candidate ∧
      ¬ LimitsApplyByAltarServiceLetter2001 c :=
  ⟨permission, fun h => noScope h.2.2.2.2⟩
#print axioms worker1_c230p2_2001_qualified_application_separate_from_1992_permission

theorem worker1_c230p2_2001_actual_service_kept_separate_from_compulsion
    (c : FemaleAltarServiceAuthorizationCase) (candidate : TemporaryLiturgicalCase)
    (priest : PhysicalPersonId)
    (policyQualified : FemaleAltarServiceMeetsLetter2001Limits c candidate)
    (member : c.priestOfDioceseAt priest c.diocese c.assessedAt)
    (performance : ActualTemporaryLiturgicalFunctionByCanon230p2 candidate) :
    ActualTemporaryLiturgicalFunctionByCanon230p2 candidate ∧
      ¬ c.authorizationRequiresFemaleServers c.authorization priest c.diocese c.assessedAt :=
  ⟨performance,
    (female_altar_service_letter_2001_scope_preserves_distinct_permission c candidate policyQualified).2.2.2.1
      priest member⟩
#print axioms worker1_c230p2_2001_actual_service_kept_separate_from_compulsion

theorem worker1_c230p2_2001_other_diocese_policy_cannot_meet_candidate_gate
    (c : FemaleAltarServiceAuthorizationCase) (candidate : TemporaryLiturgicalCase)
    (different : candidate.diocese ≠ c.diocese) :
    ¬ FemaleAltarServiceMeetsLetter2001Limits c candidate :=
  fun h => different h.2.2.2.2.2.1
#print axioms worker1_c230p2_2001_other_diocese_policy_cannot_meet_candidate_gate

theorem worker1_c230p2_2001_at_issue_can_trigger_with_exact_matching_scope
    (c : FemaleAltarServiceAuthorizationCase)
    (atIssue : c.issuedAt = c.assessedAt)
    (actual : c.facts.facts.eventOccurred c.authorization c.issuedAt)
    (bishop : c.diocesanBishopAt c.bishop c.diocese c.issuedAt)
    (permission : c.authorizesFemaleAltarService c.authorization c.bishop c.diocese c.issuedAt)
    (applies : c.letterApplicationEstablishedAt c.authorization c.diocese c.assessedAt) :
    LimitsApplyByAltarServiceLetter2001 c := by
  refine ⟨?_, actual, bishop, permission, applies⟩
  rw [atIssue]
  exact Nat.le_refl _
#print axioms worker1_c230p2_2001_at_issue_can_trigger_with_exact_matching_scope

#print axioms MaleAltarServerGroup
#print axioms FemaleAltarServiceAuthorizationCase
#print axioms LimitsApplyByAltarServiceLetter2001
#print axioms CompulsionProhibitedByAltarServiceLetter2001
#print axioms ExclusionProhibitedByAltarServiceLetter2001
#print axioms AuthorizationMeetsAltarServiceLetter2001Limits
#print axioms altar_service_letter_2001_forbids_compulsion_and_exclusion
#print axioms FemaleAltarServiceMeetsLetter2001Limits
#print axioms female_altar_service_letter_2001_scope_preserves_distinct_permission
