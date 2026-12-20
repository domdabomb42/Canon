import CanonLaw.Stage4.AdministrativeActs
import CanonLaw.Stage4.AdministrativeInterpretation
import CanonLaw.Stage4.AdministrativeRevocation
import CanonLaw.Stage4.AgeAdapters
import CanonLaw.Stage4.AssemblyRules
import CanonLaw.Stage4.BaptismalPersonhood
import CanonLaw.Stage4.DispensationAuthorityAndLimits
import CanonLaw.Stage4.DispensationCause
import CanonLaw.Stage4.DispensationClericalGuard
import CanonLaw.Stage4.DispensationCompetence
import CanonLaw.Stage4.DispensationTerritory
import CanonLaw.Stage4.OriginAndSpousalHomeReadings
import CanonLaw.Stage4.PersonsAndDomicile
import CanonLaw.Stage4.PrivilegeCessation
import CanonLaw.Stage4.PrivilegeDestruction
import CanonLaw.Stage4.PrivilegeGrantAndPossession
import CanonLaw.Stage4.ReasonAdapters
import CanonLaw.Stage4.RescriptDefinitionAndPresentation
import CanonLaw.Stage4.RescriptExtensions
import CanonLaw.Stage4.RescriptForumAndCrossReference
import CanonLaw.Stage4.ResidenceReckoning
import CanonLaw.Stage4.RightsAdapters
import CanonLaw.Stage4.Statutes
import CanonLaw.Stage4.SuccessiveDispensationCessation


-- CIC:68:main@reconciled
open CanonLaw.Stage4.RescriptDefinitionAndPresentation in
theorem worker1_c68_correct_ordinary (c : ApostolicRescriptPresentationCase) (ordinary : CanonLaw.Ontology.SubjectId) (different : Ne ordinary c.obtainerOrdinary) : Not (PresentationDutyByCanon68 c ordinary) := by
  intro duty
  cases duty with
  | required _ _ => exact different rfl
#print axioms worker1_c68_correct_ordinary
open CanonLaw.Stage4.RescriptDefinitionAndPresentation in
theorem worker1_c68_distinct_beneficiary (c : ApostolicRescriptPresentationCase) (_distinct : Ne c.obtainer c.timing.rescript.beneficiary) (none : c.timing.executor = none) (publicMatter : c.concernsPublicMatter c.timing.rescript.identity) : PresentationDutyByCanon68 c c.obtainerOrdinary := public_matter_triggers_presentation_to_obtainer_ordinary c none publicMatter
#print axioms worker1_c68_distinct_beneficiary

-- CIC:69:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c69_later_fraud_blocks (c : RescriptPresentationCase) (t u : CanonLaw.Ontology.Instant) (_earlier : t.tick < u.tick) (_permitted : MayPresentAtByCanon69 c t) (fraud : c.fraudAt c.act.identity c.executor u) : Not (MayPresentAtByCanon69 c u) := fraud_blocks_open_presentation c u fraud
#print axioms worker1_c69_later_fraud_blocks
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c69_specified_time_blocks (c : RescriptPresentationCase) (t : CanonLaw.Ontology.Instant) (specified : c.presentationTimeSpecified c.act.identity) : Not (MayPresentAtByCanon69 c t) := fun allowed => allowed.1 specified
#print axioms worker1_c69_specified_time_blocks

-- CIC:70:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c70_discretion_without_decision (c : EntrustedFavorCase) (notDecided : Not (c.decisionOf c.assessment c.act.identity c.decision)) : And (DiscretionToGrantOrDenyByCanon70 c) (Not (AuthorizedDecisionByCanon70 c)) := by
  exact And.intro (entrusting_concession_confers_discretion_before_decision c) (fun decided => notDecided decided.2.2.2)
#print axioms worker1_c70_discretion_without_decision

-- CIC:71:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c71_independent_duty_blocks_default (c : BeneficiaryRescriptCase) (duty : OtherCanonicalDutyToUse c) : Not (Canon71NoUseDutyAbsentOtherSource c) := fun noDuty => noDuty.2.2 duty
#print axioms worker1_c71_independent_duty_blocks_default
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c71_source_without_specific_duty (c : BeneficiaryRescriptCase) (isRescript : c.rescript.kind = .rescript) (sole : c.onlyForBeneficiary) (noneBinding : forall w, c.otherCanonicalSource w -> Not (c.sourceObligesUse w c.rescript.beneficiary c.rescript.identity)) : Canon71NoUseDutyAbsentOtherSource c := by
  refine And.intro isRescript (And.intro sole ?_)
  intro duty
  cases duty with
  | intro w found => exact noneBinding w found.1 found.2
#print axioms worker1_c71_source_without_specific_duty

-- CIC:72:main@reconciled
open CanonLaw.Stage4.RescriptExtensions in
theorem worker1_c72_extension_after_proposed_end (c : ExtensionCase) (earlyEnd : c.calendar.ordinalDay c.extensionEndsOn < c.calendar.ordinalDay (c.dateOf c.proposedAt)) : Not (MayExtendByCanon72 c) := by
  intro permitted
  cases permitted with
  | oneTime _ _ _ after _ => exact Nat.not_lt_of_ge after earlyEnd
#print axioms worker1_c72_extension_after_proposed_end
open CanonLaw.Stage4.RescriptExtensions in
theorem worker1_c72_unauthorized_bishop (c : ExtensionCase) (incompetent : Not (c.competentBishopForRescript c.bishop c.rescript.identity)) : Not (MayExtendByCanon72 c) := by
  intro permitted
  cases permitted with
  | oneTime _ competent _ _ _ => exact incompetent competent
#print axioms worker1_c72_unauthorized_bishop

-- CIC:73:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c73_nonoperative_law (c : ContraryLawRescriptCase) (_express : c.lawExpresslyRevokes c.contraryLaw c.rescript.identity) (inoperative : Not (c.lawOperativeAt c.contraryLaw c.revocationTime)) : Not (RevokedByContraryLawUnderCanon73 c) := fun revoked => inoperative revoked.2.2.1
#print axioms worker1_c73_nonoperative_law
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c73_prior_revocation (c : ContraryLawRescriptCase) (earlier : c.revocationTime.tick < c.rescript.issuedAt.tick) : Not (RevokedByContraryLawUnderCanon73 c) := fun revoked => Nat.not_lt_of_ge revoked.2.2.2 earlier
#print axioms worker1_c73_prior_revocation

-- CIC:74:main@reconciled
open CanonLaw.Stage4.RescriptForumAndCrossReference in
theorem worker1_c74_no_matching_external_request (c : OralFavorCase) (noRequest : forall request requester, Not (c.proofRequestedBy request requester c.beneficiary c.favor .external)) : Not (ExternalProofDutyByCanon74 c) := by
  intro duty
  cases duty with
  | intro request record =>
    cases record with
    | intro requester findings => exact noRequest request requester findings.1
#print axioms worker1_c74_no_matching_external_request
open CanonLaw.Stage4.RescriptForumAndCrossReference in
theorem worker1_c74_internal_use_without_external_request (c : OralFavorCase) (_none : Not (ExternalProofDutyByCanon74 c)) : MayUseInInternalForumByCanon74 c := oral_grant_can_be_used_in_internal_forum c
#print axioms worker1_c74_internal_use_without_external_request

-- CIC:75:main@reconciled
open CanonLaw.Stage4.RescriptForumAndCrossReference in
theorem worker1_c75_privilege_and_dispensation_boundary (c : RescriptContentCase) (hasPrivilege : c.containsPrivilege c.rescript.identity) (hasDispensation : c.containsDispensation c.rescript.identity) : And (AdditionalCanonAppliesByCanon75 c 84) (AdditionalCanonAppliesByCanon75 c 85) := by
  constructor
  exact Exists.intro .privilege (And.intro (.privilege hasPrivilege) (by unfold CanonNumberInAdditionalNormFamily; decide))
  exact Exists.intro .dispensation (And.intro (.dispensation hasDispensation) (by unfold CanonNumberInAdditionalNormFamily; decide))
#print axioms worker1_c75_privilege_and_dispensation_boundary
open CanonLaw.Stage4.RescriptForumAndCrossReference in
theorem worker1_c75_outside_following_chapters (c : RescriptContentCase) : Not (AdditionalCanonAppliesByCanon75 c 94) := by
  intro h
  cases h with
  | intro family route =>
    cases family <;> have outside := route.2.2 <;> omega
#print axioms worker1_c75_outside_following_chapters

-- CIC:76:p1@reconciled
open CanonLaw.Stage4.PrivilegeGrantAndPossession in
theorem worker1_c76p1_unscoped_grant_power (c : PrivilegeGrantCase) (notLegislator : Not (c.legislator c.act.issuer)) (outside : forall lawgiver, Not (c.delegatedPrivilegeScope lawgiver c.act.issuer c.act.identity c.act.issuedAt)) : Not (AuthorizedPrivilegeGrantByCanon76p1 c) := by
  intro allowed
  cases allowed with
  | legislator _ issuer _ => exact notLegislator issuer
  | delegatedExecutive lawgiver _ _ _ _ _ scope => exact outside lawgiver scope
#print axioms worker1_c76p1_unscoped_grant_power
open CanonLaw.Stage4.PrivilegeGrantAndPossession in
theorem worker1_c76p1_recorded_primary_benefits (c : PrivilegeGrantCase) : c.benefits c.act.identity c.act.beneficiary := (c.identifiedBenefits c.act.beneficiary).1 c.primaryIncluded
#print axioms worker1_c76p1_recorded_primary_benefits

-- CIC:76:p2@reconciled
open CanonLaw.Stage4.PrivilegeGrantAndPossession in
theorem worker1_c76p2_exact_century (c : PrivilegePossessionCase) (exactDate : c.calendar.ordinalDay (CanonLaw.Stage4.TimeComputation.defaultFinalEndpoint c.calendar.model (c.dateAt c.beginning) (.years 100)).date = c.calendar.ordinalDay (c.dateAt c.assessment)) : PresumedPrivilegeGrantByCanon76p2 c := by
  apply century_of_continuous_possession_induces_presumption
  unfold CentenaryPossession
  exact Nat.le_of_eq exactDate
#print axioms worker1_c76p2_exact_century
open CanonLaw.Stage4.PrivilegeGrantAndPossession in
theorem worker1_c76p2_immemorial_independent_of_century (c : PrivilegePossessionCase) (_short : Not (CentenaryPossession c)) (immemorial : c.immemorialPossessionEstablished c.possessor c.privilegeClaim c.assessment) : PresumedPrivilegeGrantByCanon76p2 c := established_immemorial_possession_induces_presumption c immemorial
#print axioms worker1_c76p2_immemorial_independent_of_century

-- CIC:77:main@reconciled
open CanonLaw.Stage4.AdministrativeInterpretation in
theorem worker1_c77_unlisted_actual_beneficiary_has_no_favor (c : PrivilegeInterpretationCase) (person : CanonLaw.Ontology.SubjectId) (actual : c.actualBeneficiary c.privilege person) (noFavor : Not (c.confersRealFavorUnderReading c.base person)) : Not (PrivilegeReadingByCanon77 c) := strict_doubt_without_favor_cannot_interpret_privilege c person actual noFavor
#print axioms worker1_c77_unlisted_actual_beneficiary_has_no_favor

-- CIC:78:p1@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c78p1_no_privilege_no_presumption (e : PrivilegeDurationEvidence) (act : CanonLaw.Ontology.ActId) (notPrivilege : Not (e.isPrivilege act)) : Not (PresumedPerpetualByCanon78p1 e act) := fun presumed => notPrivilege presumed.1
#print axioms worker1_c78p1_no_privilege_no_presumption
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c78p1_only_future_findings (e : PrivilegeDurationEvidence) (privilege : CanonLaw.Ontology.ActId) (actual : e.isPrivilege privilege) (future : forall f, e.accepted f -> f.content.privilege = privilege -> e.assessedAt.tick < f.foundAt.tick) : PresumedPerpetualByCanon78p1 e privilege := by
  apply reports_without_accepted_findings_do_not_defeat_presumption e privilege actual
  intro contrary
  cases contrary with
  | intro f h => exact Nat.not_lt_of_ge h.2.2 (future f h.1 h.2.1)
#print axioms worker1_c78p1_only_future_findings

-- CIC:78:p2@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c78p2_juridic_extinction (c : PersonalPrivilegeCase) (holder : CanonLaw.Ontology.JuridicPersonId) (same : c.person = .juridic holder) (personal : c.followsPerson c.grant c.person) (extinct : c.juridicExtinctionOf c.extinctionEvent holder) : ExtinguishedByCanon78p2 c := by
  apply personal_privilege_ends_at_holder_extinction c personal
  simpa [PrivilegeHolderExtinguished, same] using extinct
#print axioms worker1_c78p2_juridic_extinction
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c78p2_other_physical_death_not_extinction (c : PersonalPrivilegeCase) (holder : CanonLaw.Ontology.PhysicalPersonId) (same : c.person = .physical holder) (notHolderDeath : Not (c.deathOf c.extinctionEvent holder)) : Not (ExtinguishedByCanon78p2 c) := by
  apply another_persons_extinction_does_not_end_this_privilege c
  simpa [PrivilegeHolderExtinguished, same] using notHolderDeath
#print axioms worker1_c78p2_other_physical_death_not_extinction

-- CIC:78:p3@reconciled
open CanonLaw.Stage4.PrivilegeDestruction in
theorem worker1_c78p3_already_ended_no_revival (c : LocalRestorationCase) (notInForce : Not (c.destruction.privilegeInForceBeforeDestruction c.destruction.privilege.act.identity c.destruction.destructionTime)) : Not (RevivesByCanon78p3 c) := by
  intro revival
  cases revival with
  | timely ceased _ _ =>
    cases ceased with
    | complete inForce _ => exact notInForce inForce
#print axioms worker1_c78p3_already_ended_no_revival
open CanonLaw.Stage4.PrivilegeDestruction in
theorem worker1_c78p3_distinct_events (c : LocalRestorationCase) (same : c.restorationEvent = c.destruction.destructionEvent) : False := c.distinctRestoration same
#print axioms worker1_c78p3_distinct_events

-- CIC:79:main@reconciled
open CanonLaw.Stage4.AdministrativeRevocation in
theorem worker1_c79_same_beneficiary (c : PrivilegeRevocationCase) : c.revocation.original.beneficiary = c.privilege.act.beneficiary := congrArg CanonLaw.Stage4.AdministrativeActs.SingularAct.beneficiary c.sameGrant
#print axioms worker1_c79_same_beneficiary
open CanonLaw.Stage4.AdministrativeRevocation in
theorem worker1_c79_no_qualified_revocation (c : PrivilegeRevocationCase) (t : CanonLaw.Ontology.Instant) (none : Not (QualifiedRevocation c.revocation)) : Not (CeasedByRevocationUnderCanon79 c t) := fun cessation => none cessation.1
#print axioms worker1_c79_no_qualified_revocation

-- CIC:80:p1@reconciled
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c80p1_incompetent_acceptance (c : PrivilegeCase) (noneCompetent : forall authority time, c.acceptedBy c.renunciationAct authority time -> Not (c.authorityCompetentToAccept authority c.act.identity time)) : Not (CeasedByCanon80Renunciation c) := by
  intro ceased
  rcases ceased.2.2 with ⟨authority, time, accepted, competent, _⟩
  exact noneCompetent authority time accepted competent
#print axioms worker1_c80p1_incompetent_acceptance
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c80p1_early_acceptance (c : PrivilegeCase) (allEarly : forall authority time, c.acceptedBy c.renunciationAct authority time -> time.tick < c.renouncedAt.tick) : Not (CeasedByCanon80Renunciation c) := by
  intro ceased
  rcases ceased.2.2 with ⟨authority, time, accepted, _, order⟩
  exact Nat.not_lt_of_ge order (allEarly authority time accepted)
#print axioms worker1_c80p1_early_acceptance

-- CIC:80:p2@reconciled
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c80p2_shared_benefit_blocks_renunciation (c : PrivilegeCase) (p : CanonLaw.Ontology.PhysicalPersonId) (individual : c.beneficiary = .individual p) (_same : c.renouncer = .physical p) (notSole : Not c.grantedOnlyToIndividual) : Not (MayRenounceUnderCanon80 c) := by
  unfold MayRenounceUnderCanon80
  rw [individual]
  exact fun allowed => notSole allowed.2
#print axioms worker1_c80p2_shared_benefit_blocks_renunciation
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c80p2_permission_without_renunciation (c : PrivilegeCase) (p : CanonLaw.Ontology.PhysicalPersonId) (individual : c.beneficiary = .individual p) (same : c.renouncer = .physical p) (sole : c.grantedOnlyToIndividual) (_notYet : Not (ActualRenunciation c)) : MayRenounceUnderCanon80 c := individual_may_renounce_individual_grant c p individual same sole
#print axioms worker1_c80p2_permission_without_renunciation

-- CIC:80:p3@reconciled
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c80p3_individual_dignity_block (c : PrivilegeCase) (person : CanonLaw.Ontology.PhysicalPersonId) (individual : c.renouncer = .physical person) (dignity : c.grantedForDignity) : Not (MayRenounceUnderCanon80 c) := individual_cannot_renounce_dignity_grant c person individual dignity
#print axioms worker1_c80p3_individual_dignity_block
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c80p3_juridic_dignity_harm_blocks (c : PrivilegeCase) (place : CanonLaw.Ontology.TerritoryId) (dignity : c.beneficiary = .dignityOfPlace place) (harm : c.harmsChurchOrOthers) : Not (MayRenounceUnderCanon80 c) := by
  unfold MayRenounceUnderCanon80
  rw [dignity]
  exact dignity_grant_to_juridic_person_requires_no_harm c harm
#print axioms worker1_c80p3_juridic_dignity_harm_blocks

-- CIC:81:main@reconciled
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c81_unselected_clause_removes_protection (c : PrivilegeIssuerExpiryCase) (clause : PleasureClause) (present : c.containsPleasureClause c.privilege.identity clause) : Not (ProtectedFromIssuerExpiryByCanon81 c) := express_pleasure_clause_removes_canon81_protection c clause present
#print axioms worker1_c81_unselected_clause_removes_protection
open CanonLaw.Stage4.AdministrativeActs in
theorem worker1_c81_wrong_grantor (c : PrivilegeIssuerExpiryCase) (different : Ne c.grantor c.privilege.issuer) : False := different c.sameGrantor
#print axioms worker1_c81_wrong_grantor

-- CIC:82:main@reconciled
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c82_burdensome_nonuse_without_prescription (c : PrivilegeUseCase) (_burdensome : c.burdensOthers) (_nonuse : c.nonUse) (noPrescription : Not c.legitimatePrescription) : Not (CeasedByCanon82Use c) := fun ceased => noPrescription ceased.2
#print axioms worker1_c82_burdensome_nonuse_without_prescription
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c82_unburdensome_contrary_use (c : PrivilegeUseCase) (unburdensome : Not c.burdensOthers) (_contrary : c.contraryUse) : Not (CeasedByCanon82Use c) := unburdensome_privilege_survives_nonuse c unburdensome
#print axioms worker1_c82_unburdensome_contrary_use

-- CIC:83:p1@reconciled
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c83p1_future_term_does_not_expire (c : PrivilegeTermCase) (future : forall t, c.termEndsAt c.privilege.act.identity t -> c.assessedAt.tick < t.tick) : Not (ElapsedPrivilegeTerm c) := by
  intro elapsed
  cases elapsed with
  | intro endpoint facts => exact Nat.not_lt_of_ge facts.2.2 (future endpoint facts.1)
#print axioms worker1_c83p1_future_term_does_not_expire
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c83p1_no_unrelated_case_in_count (c : PrivilegeTermCase) (used : CanonLaw.Ontology.ActId) (unrelated : Not (c.completedCaseOf used c.privilege.act.identity c.assessedAt)) : Not (used ∈ c.casesUsed) := fun listed => unrelated ((c.completeCases used).1 listed)
#print axioms worker1_c83p1_no_unrelated_case_in_count

-- CIC:83:p2@reconciled
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c83p2_no_actual_judgment (c : ChangedCircumstancesCase) (absent : Not (c.actualJudgmentBy c.judgment c.authority c.judgedAt)) : Not (CeasedByCanon83p2 c) := fun ceased => absent ceased.2.2.1
#print axioms worker1_c83p2_no_actual_judgment
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c83p2_change_not_judged_causal (c : ChangedCircumstancesCase) (noHarm : Not (c.judgedHarmfulBecauseOfChange c.judgment c.privilege.act.identity c.changeEvent)) (noIllicit : Not (c.judgedIllicitUseBecauseOfChange c.judgment c.privilege.act.identity c.changeEvent)) : Not (CeasedByCanon83p2 c) := by
  intro ceased
  cases ceased.2.2.2 with
  | inl harmful => exact noHarm harmful
  | inr illicit => exact noIllicit illicit
#print axioms worker1_c83p2_change_not_judged_causal

-- CIC:84:main@reconciled
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c84_abuse_without_warning_context (c : PrivilegeAbuseCase) : DeservesDeprivationByCanon84 c := And.intro c.abuseOccurred c.abuseRelevant
#print axioms worker1_c84_abuse_without_warning_context
open CanonLaw.Stage4.PrivilegeCessation in
theorem worker1_c84_grave_see_notification (c : WarnedPrivilegeAbuseCase) (grave : c.case.abuseGrave c.case.abuse.id) (granted : c.grantedByApostolicSee) : And (DutyToNotifyApostolicSeeByCanon84 c) (Not (DutyToDepriveByCanon84 c)) := apostolic_grant_requires_notification_not_own_grant_route c grave granted
#print axioms worker1_c84_grave_see_notification

-- CIC:85:main@reconciled
open CanonLaw.Stage4.DispensationAuthorityAndLimits in
theorem worker1_c85_no_operative_power_law (m : GrantingAuthorityModel) (noExecutive : Not (m.executivePowerHeld m.matter.proposedAct.issuer m.matter.proposedAct.issuedAt)) (noOperative : forall witness, Not (m.grantLawOperativeAt witness m.matter.proposedAct.issuedAt)) (noDelegation : forall grantor, Not (m.legitimateDelegation grantor m.matter.proposedAct.issuer m.matter.law m.matter.particularCase m.matter.proposedAct.issuedAt)) : Not (GrantableUnderCanon85 m) := by
  intro grantable
  cases grantable.2 with
  | executive power _ => exact noExecutive power
  | explicitLaw witness _ operative => exact noOperative witness operative
  | implicitLaw witness _ operative => exact noOperative witness operative
  | delegation grantor delegated => exact noDelegation grantor delegated
#print axioms worker1_c85_no_operative_power_law

-- CIC:86:main@reconciled
open CanonLaw.Stage4.DispensationAuthorityAndLimits in
theorem worker1_c86_no_overlap_despite_same_target (c : ConstitutiveLimitCase) (target : ConstitutiveTarget) (essential incidental : String) (_different : Ne essential incidental) (_essential : c.essentiallyConstitutes c.authority.matter.law target essential) (_touched : c.proposedRelaxationTouches c.authority.matter.proposedAct.identity target incidental) (noOverlap : forall t content, c.essentiallyConstitutes c.authority.matter.law t content -> Not (c.proposedRelaxationTouches c.authority.matter.proposedAct.identity t content)) : Not (BarredExtentByCanon86 c) := by
  intro barred
  cases barred with
  | intro t h =>
    cases h with
    | intro content facts => exact noOverlap t content facts.1 facts.2
#print axioms worker1_c86_no_overlap_despite_same_target

-- CIC:87:p1@reconciled
open CanonLaw.Stage4.DispensationCompetence in
theorem worker1_c87p1_outside_subject_and_territory (c : DispensationCompetenceCase) (notSubject : Not (c.subjectOf c.faithful c.authority.matter.proposedAct.issuer c.authority.matter.proposedAct.issuedAt)) (notPresent : Not (c.actuallyPresentIn c.faithful c.territory c.authority.matter.proposedAct.issuedAt)) : Not (ScopeOfCanon87p1 c) := by
  unfold ScopeOfCanon87p1
  intro withinScope
  cases withinScope with
  | inl territorial =>
    cases territorial.2 with
    | inl subject => exact notSubject subject
    | inr present => exact notPresent present
  | inr subject => exact notSubject subject.2
#print axioms worker1_c87p1_outside_subject_and_territory
open CanonLaw.Stage4.DispensationCompetence in
theorem worker1_c87p1_wrong_beneficiary (c : DispensationCompetenceCase) (different : Ne c.faithful c.authority.matter.proposedAct.beneficiary) : False := different c.sameBeneficiary
#print axioms worker1_c87p1_wrong_beneficiary

-- CIC:87:p2@reconciled
open CanonLaw.Stage4.DispensationCompetence in
theorem worker1_c87p2_past_difficulty_not_simultaneous (c : DispensationCompetenceCase) (past : CanonLaw.Ontology.Instant) (_earlier : past.tick < c.authority.matter.proposedAct.issuedAt.tick) (_difficultBefore : c.difficultRecourseToHolySee c.authority.matter.proposedAct.identity past) (easyNow : Not (c.difficultRecourseToHolySee c.authority.matter.proposedAct.identity c.authority.matter.proposedAct.issuedAt)) : Not (EmergencyOrdinaryRouteByCanon87p2 c) := by
  intro route
  exact easyNow route.2.2.2.2.2.2.1
#print axioms worker1_c87p2_past_difficulty_not_simultaneous

-- CIC:88:main@reconciled
open CanonLaw.Stage4.DispensationCompetence in
theorem worker1_c88_outside_local_jurisdiction (c : DispensationCompetenceCase) (notSubject : Not (c.subjectOf c.faithful c.authority.matter.proposedAct.issuer c.authority.matter.proposedAct.issuedAt)) (notPresent : Not (c.actuallyPresentIn c.faithful c.territory c.authority.matter.proposedAct.issuedAt)) : Not (LocalOrdinaryRouteByCanon88 c) := by
  intro route
  cases route.2.2.2.2.1 with
  | inl subject => exact notSubject subject
  | inr present => exact notPresent present
#print axioms worker1_c88_outside_local_jurisdiction

-- CIC:89:main@reconciled
open CanonLaw.Stage4.DispensationClericalGuard in
theorem worker1_c89_expired_grants_do_not_suffice (c : ClericalDispensationCase) (role : HasCanon89Role c) (inoperative : forall w, Not (c.expressGrantOperativeAt w c.authority.matter.proposedAct.issuedAt)) : Not (GrantableWithCanon89Guard c) := by
  apply minister_without_express_grant_cannot_pass_canon89_guard c role
  intro express
  cases express with
  | intro w grant => exact inoperative w grant.2
#print axioms worker1_c89_expired_grants_do_not_suffice

-- CIC:90:p1@reconciled
open CanonLaw.Stage4.DispensationCause in
theorem worker1_c90p1_past_legislator_does_not_exempt (c : CauseCase) (previous : CanonLaw.Ontology.Instant) (_earlier : previous.tick < c.matter.proposedAct.issuedAt.tick) (_wasLegislator : c.issuerIsLegislatorOrSuperior c.matter.proposedAct.issuer c.matter.law previous) (insufficient : c.assessment c.matter.proposedAct.identity c.matter.proposedAct.issuedAt = .insufficient) (notNow : Not (c.issuerIsLegislatorOrSuperior c.matter.proposedAct.issuer c.matter.law c.matter.proposedAct.issuedAt)) : And (IllicitForInsufficientCauseByCanon90p1 c) (InvalidForInsufficientCauseByCanon90p1 c) := insufficient_cause_by_other_issuer_is_illicit_and_invalid c insufficient notNow
#print axioms worker1_c90p1_past_legislator_does_not_exempt

-- CIC:90:p2@reconciled
open CanonLaw.Stage4.DispensationCause in
theorem worker1_c90p2_unexamined_doubt_no_route (c : CauseCase) (notConsidered : Not (c.consideredCircumstances c.matter.proposedAct.identity c.matter.proposedAct.issuedAt)) : Not (ValidAndLicitUnderDoubtByCanon90p2 c) := by
  intro accepted
  cases accepted with
  | establishedDoubt doubt => exact notConsidered (c.doubtRequiresConsideration doubt).1
#print axioms worker1_c90p2_unexamined_doubt_no_route
open CanonLaw.Stage4.DispensationCause in
theorem worker1_c90p2_scope_ecclesiastical (c : CauseCase) : c.matter.merelyEcclesiastical c.matter.law := c.ecclesiasticalLaw
#print axioms worker1_c90p2_scope_ecclesiastical

-- CIC:91:main@reconciled
open CanonLaw.Stage4.DispensationTerritory in
theorem worker1_c91_known_contrary_without_selection (c : TerritorialDispensationCase) (w : CanonLaw.Ontology.WitnessId) (known : c.expresslyProhibitsTravelerDispensation w c.holder c.holderTerritory c.dispensation.matter.law c.recipient c.dispensation.matter.proposedAct.issuedAt) : HasEstablishedExpressContrary c := Exists.intro w known
#print axioms worker1_c91_known_contrary_without_selection
open CanonLaw.Stage4.DispensationTerritory in
theorem worker1_c91_absent_power_blocks (c : TerritorialDispensationCase) (absent : Not (CanonLaw.Stage4.DispensationAuthorityAndLimits.GrantableUnderCanon85 c.dispensation)) : Not (MayExerciseDispensingPowerByCanon91 c) := absence_of_power_blocks_all_canon91_routes c absent
#print axioms worker1_c91_absent_power_blocks

-- CIC:92:main@reconciled
open CanonLaw.Stage4.AdministrativeInterpretation in
theorem worker1_c92_broad_not_valid_reading (c : DispensationInterpretationCase) (reading : InterpretationCase) (broad : reading.proposedWidth = some .broad) : Not (ReadingByCanon92 c reading) := by
  intro accepted
  have width := accepted.2.2
  rw [broad] at width
  cases width
#print axioms worker1_c92_broad_not_valid_reading
open CanonLaw.Stage4.AdministrativeInterpretation in
theorem worker1_c92_lexical_bar (c : DispensationInterpretationCase) (reading : InterpretationCase) (notWords : Not (WordsAllow reading)) : Not (ReadingByCanon92 c reading) := fun accepted => notWords accepted.2.1
#print axioms worker1_c92_lexical_bar

-- CIC:93:main@reconciled
open CanonLaw.Stage4.SuccessiveDispensationCessation in
theorem worker1_c93_notice_earlier_than_assessment (c : SuccessiveDispensationCase) (noticeAt : CanonLaw.Ontology.Instant) (distinct : Ne c.revocation c.dispensation) (target : c.revokes c.revocation c.dispensation) (issued : c.revocationIssuedBy c.revocation c.revocationIssuer c.revokedAt) (competent : c.competentRevoker c.revocationIssuer c.dispensation c.revokedAt) (notice : c.notifiedBeneficiary c.revocation c.beneficiary noticeAt) (afterGrant : c.grantedAt.tick <= c.revokedAt.tick) (ordered : c.revokedAt.tick <= noticeAt.tick) (prior : noticeAt.tick < c.assessedAt.tick) : AnalogousPrivilegeCessationGround c := .revocation noticeAt distinct target issued competent notice afterGrant ordered (Nat.le_of_lt prior)
#print axioms worker1_c93_notice_earlier_than_assessment
open CanonLaw.Stage4.SuccessiveDispensationCessation in
theorem worker1_c93_actual_motivating_cause (c : SuccessiveDispensationCase) : c.motivatingCauseOf c.dispensation c.motivatingCause := c.actualMotivatingCause
#print axioms worker1_c93_actual_motivating_cause
open CanonLaw.Stage4.SuccessiveDispensationCessation in
theorem worker1_c93_not_successive (c : SuccessiveDispensationCase) (absent : Not (c.successive c.dispensation)) : Not (CeasedByCanon93 c) := non_successive_dispensation_has_no_canon93_cessation_route c absent
#print axioms worker1_c93_not_successive

-- CIC:94:p1@reconciled
open CanonLaw.Stage4.Statutes in
theorem worker1_c94p1_defines_this_entity (c : ProperStatutesCase) (topic : StatuteTopic) (proper : IsProperStatutesByCanon94p1 c) : c.defines c.ordinance c.entity.identity topic := proper.2 topic
#print axioms worker1_c94p1_defines_this_entity

-- CIC:94:p2@reconciled
open CanonLaw.Stage4.Statutes in
theorem worker1_c94p2_juridic_legitimate_member (c : ProperStatutesCase) (p : CanonLaw.Ontology.JuridicPersonId) (persons : c.entity.kind = .persons) (member : c.legitimateMember (.juridic p) c.entity.identity) : BoundByCanon94p2 c (.juridic p) := legitimate_member_bound_by_persons_statutes c (.juridic p) persons member
#print axioms worker1_c94p2_juridic_legitimate_member
open CanonLaw.Stage4.Statutes in
theorem worker1_c94p2_things_nondirector (c : ProperStatutesCase) (p : CanonLaw.Ontology.SubjectId) (things : c.entity.kind = .things) (absent : Not (c.directs p c.entity.identity)) : Not (BoundByCanon94p2 c p) := by
  intro bound
  cases bound with
  | personAggregate persons _ => rw [things] at persons; cases persons
  | thingAggregate _ director => exact absent director
#print axioms worker1_c94p2_things_nondirector

-- CIC:94:p3@reconciled
open CanonLaw.Stage4.Statutes in
theorem worker1_c94p3_no_legislative_promulgation (c : LegislativeStatutePrescript) (_enacted : c.enactedByLegislativePower c.enactmentEvent c.provision) (notLegislativePromulgation : Not (c.promulgatedByLegislativePower c.promulgationEvent c.provision)) : Not (GovernedAsLawByCanon94p3 c) := by
  intro route
  cases route with
  | legislativePrescript _ promulgated => exact notLegislativePromulgation promulgated
#print axioms worker1_c94p3_no_legislative_promulgation

-- CIC:95:p1@reconciled
open CanonLaw.Stage4.AssemblyRules in
theorem worker1_c95p1_missing_topic_content (c : AssemblyRuleContext) (r : OrderRule) (_adopted : c.adoptedRule r) (_same : r.assembly = c.assembly.event) (absent : Not (c.definesTopic r r.topic)) : Not (IsRuleOfOrderByCanon95p1 c r) := fun h => absent h.2.2
#print axioms worker1_c95p1_missing_topic_content
open CanonLaw.Stage4.AssemblyRules in
theorem worker1_c95p1_prospective_rule_definition (c : AssemblyRuleContext) (r : OrderRule) (adopted : c.adoptedRule r) (same : r.assembly = c.assembly.event) (content : c.definesTopic r r.topic) : IsRuleOfOrderByCanon95p1 c r := And.intro adopted (And.intro same content)
#print axioms worker1_c95p1_prospective_rule_definition

-- CIC:95:p2@reconciled
open CanonLaw.Stage4.AssemblyRules in
theorem worker1_c95p2_nonparticipant_no_observance_or_violation (c : AssemblyCase) (r : OrderRule) (person : CanonLaw.Ontology.SubjectId) (absent : Not (c.participates person c.assembly.event)) : And (Not (Canon95Observed c r person)) (Not (Canon95Violation c r person)) := by
  have noDuty := canon95_nonparticipant_not_bound c r person absent
  exact And.intro (fun observed => noDuty observed.1) (fun violation => noDuty violation.1)
#print axioms worker1_c95p2_nonparticipant_no_observance_or_violation
open CanonLaw.Stage4.AssemblyRules in
theorem worker1_c95p2_bound_without_conduct_not_observed (c : AssemblyCase) (r : OrderRule) (person : CanonLaw.Ontology.SubjectId) (binds : Canon95Binds c r person) (noConduct : Not (r.requiredConduct person)) : And (Canon95Violation c r person) (Not (Canon95Observed c r person)) := And.intro (And.intro binds noConduct) (fun observed => noConduct observed.2)
#print axioms worker1_c95p2_bound_without_conduct_not_observed

-- CIC:96:main@reconciled
open CanonLaw.Stage4.BaptismalPersonhood in
theorem worker1_c96_known_effective_sanction (c : BaptismalPersonCase) (act : CanonLaw.Ontology.ActId) (right : String) (lawful : c.legitimatelyIssued act) (operative : c.sanctionOperativeAt act c.assessedAt) (blocks : c.blocksDutyOrRight act c.person .right right c.assessedAt) : And (ConstitutedPersonByCanon96 c) (Not (HasProperRightByCanon96 c right)) := by
  exact And.intro (coherent_baptism_constitutes_person c) (sanctioned_right_is_blocked_but_other_rights_are_not_inferred_blocked c right (Exists.intro act (And.intro lawful (And.intro operative blocks))))
#print axioms worker1_c96_known_effective_sanction
open CanonLaw.Stage4.BaptismalPersonhood in
theorem worker1_c96_right_not_blocked_by_expired_sanctions (c : BaptismalPersonCase) (right : String) (expired : forall act, c.legitimatelyIssued act -> Not (c.sanctionOperativeAt act c.assessedAt)) : Not (LawfulSanctionBlocks c .right right) := by
  intro blocked
  cases blocked with
  | intro act grounds => exact expired act grounds.1 grounds.2.1
#print axioms worker1_c96_right_not_blocked_by_expired_sanctions

-- CIC:97:p1@reconciled
open CanonLaw.Stage4.Pilot97 in
theorem worker1_c97p1_eighteen_inclusive (c : Case) (p : CanonLaw.Ontology.PhysicalPersonId) (age : validatedCompletedYears c p 18) : And (majorAge c p) (Not (minorAge c p)) := boundary_eighteen c p age
#print axioms worker1_c97p1_eighteen_inclusive
open CanonLaw.Stage4.Pilot97 in
theorem worker1_c97p1_missing_neither (c : Case) (p : CanonLaw.Ontology.PhysicalPersonId) (missing : c.model.ageAt p c.instant = none) : And (Not (majorAge c p)) (Not (minorAge c p)) := by
  have h := missing_age_no_classification c p missing
  exact And.intro h.1 h.2.1
#print axioms worker1_c97p1_missing_neither

-- CIC:97:p2@reconciled
open CanonLaw.Stage4 in
theorem worker1_c97p2_infant_deemed (c : Pilot99.ReasonCase) (p : CanonLaw.Ontology.PhysicalPersonId) (age : Pilot97.validatedCompletedYears c.ageCase p 6) : And (Pilot99.deemedNonSelfResponsible c p) (Not (Pilot99.PresumedUseOfReason c p)) := by
  have infant := Pilot97.boundary_six c.ageCase p age
  exact And.intro (Pilot99.canon97_infant_deeming c p infant) (Pilot99.infant_not_presumed_by_age c p infant)
#print axioms worker1_c97p2_infant_deemed
open CanonLaw.Stage4 in
theorem worker1_c97p2_seven_presumption (c : Pilot99.ReasonCase) (p : CanonLaw.Ontology.PhysicalPersonId) (age : Pilot97.validatedCompletedYears c.ageCase p 7) : And (Pilot99.PresumedUseOfReason c p) (Not (Pilot97.infantByAge c.ageCase p)) := Pilot99.seven_year_boundary_presumed c p age
#print axioms worker1_c97p2_seven_presumption

-- CIC:98:p1@reconciled
open CanonLaw.Stage4.Pilot98 in
theorem worker1_c98p1_major_holds_right (c : RightsCase) (p : CanonLaw.Ontology.PhysicalPersonId) (r : RightId) (major : CanonLaw.Stage4.Pilot97.majorAge c.reasonCase.ageCase p) (held : c.holdsRight p r c.reasonCase.ageCase.instant) : GeneralExercise c p r := canon98_major_own_right c p r major held
#print axioms worker1_c98p1_major_holds_right
open CanonLaw.Stage4.Pilot98 in
theorem worker1_c98p1_major_no_right (c : RightsCase) (p : CanonLaw.Ontology.PhysicalPersonId) (r : RightId) (_major : CanonLaw.Stage4.Pilot97.majorAge c.reasonCase.ageCase p) (notHeld : Not (c.holdsRight p r c.reasonCase.ageCase.instant)) : Not (GeneralExercise c p r) := no_right_no_general_exercise c p r notHeld
#print axioms worker1_c98p1_major_no_right

-- CIC:98:p2@reconciled
open CanonLaw.Stage4.Pilot98 in
theorem worker1_c98p2_earlier_bishop_decision (c : CivilCase) (p : CanonLaw.Ontology.PhysicalPersonId) (m : MatterId) (j : CanonLaw.Ontology.JurisdictionId) (d : BishopDecision c p m j) (_earlier : d.event.occurredAt.tick < c.rights.reasonCase.ageCase.instant.tick) : Not (CivilAppointmentRequirement c p m j) := bishop_exception_blocks_appointment_default c p m j d
#print axioms worker1_c98p2_earlier_bishop_decision
open CanonLaw.Stage4.Pilot98 in
theorem worker1_c98p2_decision_applicable (c : CivilCase) (p : CanonLaw.Ontology.PhysicalPersonId) (m : MatterId) (j : CanonLaw.Ontology.JurisdictionId) (d : BishopDecision c p m j) : c.decisionStillApplicable d.act.id p m j c.rights.reasonCase.ageCase.instant := d.stillApplicable
#print axioms worker1_c98p2_decision_applicable

-- CIC:99:main@reconciled
open CanonLaw.Stage4.Pilot99 in
theorem worker1_c99_both_legal_effects (c : ReasonCase) (p : CanonLaw.Ontology.PhysicalPersonId) (habitual : establishedHabitualLackOfReason c p) : And (deemedNonSelfResponsible c p) (legallyAssimilatedToInfant c p) := canon99_two_effects c p habitual
#print axioms worker1_c99_both_legal_effects
open CanonLaw.Stage4.Pilot99 in
theorem worker1_c99_no_habitual_no_assimilation (c : ReasonCase) (p : CanonLaw.Ontology.PhysicalPersonId) (noHabitual : Not (establishedHabitualLackOfReason c p)) : Not (LegallyAssimilatedToInfant c p) := by
  intro assimilated
  cases assimilated with
  | byHabitualLack habitual => exact noHabitual habitual
#print axioms worker1_c99_no_habitual_no_assimilation

-- CIC:100:main@reconciled
open CanonLaw.Stage4.PersonsAndDomicile in
theorem worker1_c100_arbitrary_place_not_travel (f : PlaceFacts) (p : CanonLaw.Ontology.PhysicalPersonId) (place : CanonLaw.Ontology.TerritoryId) (t : CanonLaw.Ontology.Instant) (absent : Not (f.presentAt p place t)) : Not (travelerAt f p place t) := fun traveler => absent traveler.1
#print axioms worker1_c100_arbitrary_place_not_travel
open CanonLaw.Stage4.PersonsAndDomicile in
theorem worker1_c100_visit_without_residence (f : PlaceFacts) (p : CanonLaw.Ontology.PhysicalPersonId) (place home : CanonLaw.Ontology.TerritoryId) (t : CanonLaw.Ontology.Instant) (present : f.presentAt p place t) (notDomicile : Not (f.domicile p place t)) (notQuasi : Not (f.quasiDomicile p place t)) (retained : f.domicile p home t) (_notResidence : Not (f.resides p place t)) : travelerAt f p place t := And.intro present (And.intro notDomicile (And.intro notQuasi (Exists.intro home (Or.inl retained))))
#print axioms worker1_c100_visit_without_residence

-- CIC:101:p1@reconciled
open CanonLaw.Stage4.OriginAndSpousalHomeReadings in
theorem worker1_c101p1_maternal_quasi_when_domicile_retained (c : ParentalOriginCase) (quasi domicile : CanonLaw.Ontology.TerritoryId) (_atQuasi : c.homes.quasiDomicile c.mother quasi c.birth.occurredAt) (retained : c.homes.domicile c.mother domicile c.birth.occurredAt) (notDomicile : Not (c.homes.domicile c.mother quasi c.birth.occurredAt)) : Not (MaternalHome c quasi) := by
  intro route
  cases route with
  | inl direct => exact notDomicile direct
  | inr fallback => exact fallback.1 domicile retained
#print axioms worker1_c101p1_maternal_quasi_when_domicile_retained

-- CIC:101:p2@reconciled
open CanonLaw.Stage4.OriginAndSpousalHomeReadings in
theorem worker1_c101p2_foundling_without_birth_evidence (c : SpecialOriginCase) (f : AbandonedFindingEvidence) (abandoned : c.abandoned c.child) (accepted : c.acceptsFindingEvidence f) (same : f.child = c.child) (sameFacts : f.facts = c.facts) (priority : c.priority = .abandonedFirst) (_noBirthEvidence : forall b, Not (c.acceptsBirthEvidence b)) : OriginByCanon101 c f.foundPlace := abandoned_child_uses_identified_special_route c f abandoned accepted same sameFacts (Or.inr (Or.inl priority))
#print axioms worker1_c101p2_foundling_without_birth_evidence
open CanonLaw.Stage4.OriginAndSpousalHomeReadings in
theorem worker1_c101p2_transient_birth_without_discovery (c : SpecialOriginCase) (b : TransientBirthEvidence) (transient : ChildOfTransients c) (accepted : c.acceptsBirthEvidence b) (same : b.parental.child = c.child) (sameFacts : b.parental.facts = c.facts) (notAbandoned : Not (c.abandoned c.child)) (_noFinding : forall f, Not (c.acceptsFindingEvidence f)) : OriginByCanon101p2 c b.birthPlace := .transients b transient accepted same sameFacts (Or.inl notAbandoned)
#print axioms worker1_c101p2_transient_birth_without_discovery

-- CIC:102:p1@reconciled
open CanonLaw.Stage4.ResidenceReckoning in
theorem worker1_c102p1_unrecognized_scope (w : ResidenceWorld) (p : CanonLaw.Ontology.PhysicalPersonId) (scope : PlaceScope) (t : CanonLaw.Ontology.Instant) (notScope : Not (w.scopeRecognizedAt scope t)) : Not (DomicileAcquired w p scope t) := by
  intro acquired
  cases acquired with
  | intention _ _ _ recognized _ _ => exact notScope recognized
  | fiveYears episode _ => exact notScope (episode.recognizedThroughout episode.ending episode.ordered (Nat.le_refl _))
#print axioms worker1_c102p1_unrecognized_scope
open CanonLaw.Stage4.ResidenceReckoning in
theorem worker1_c102p1_intention_requires_scope_and_residence (w : ResidenceWorld) (p : CanonLaw.Ontology.PhysicalPersonId) (scope : PlaceScope) (t : CanonLaw.Ontology.Instant) (recognized : w.scopeRecognizedAt scope t) (residence : w.resides p scope.territory t) (intent : w.intendsPermanentUnlessCalled p scope.territory t) : DomicileAcquired w p scope t := .intention p scope t recognized residence intent
#print axioms worker1_c102p1_intention_requires_scope_and_residence

-- CIC:102:p2@reconciled
open CanonLaw.Stage4.ResidenceReckoning in
theorem worker1_c102p2_unrecognized_scope (w : ResidenceWorld) (p : CanonLaw.Ontology.PhysicalPersonId) (scope : PlaceScope) (t : CanonLaw.Ontology.Instant) (notScope : Not (w.scopeRecognizedAt scope t)) : Not (QuasiDomicileAcquired w p scope t) := by
  intro acquired
  cases acquired with
  | intention _ _ _ recognized _ _ => exact notScope recognized
  | threeMonths episode _ => exact notScope (episode.recognizedThroughout episode.ending episode.ordered (Nat.le_refl _))
#print axioms worker1_c102p2_unrecognized_scope
open CanonLaw.Stage4.ResidenceReckoning in
theorem worker1_c102p2_three_month_intention (w : ResidenceWorld) (p : CanonLaw.Ontology.PhysicalPersonId) (scope : PlaceScope) (t : CanonLaw.Ontology.Instant) (recognized : w.scopeRecognizedAt scope t) (residence : w.resides p scope.territory t) (intent : w.intendsAtLeastThreeMonthsUnlessCalled p scope.territory t) : QuasiDomicileAcquired w p scope t := .intention p scope t recognized residence intent
#print axioms worker1_c102p2_three_month_intention
