import CanonLaw.Stage4.FaithfulRights
import CanonLaw.Stage4.OfficeLossRoutes
import CanonLaw.Stage4.OfficeNoticeAndEmeritus
import CanonLaw.Stage4.OfficeRemoval
import CanonLaw.Stage4.PeopleOfGod
import CanonLaw.Stage4.PrescriptionGoodFaith
import CanonLaw.Stage4.PrescriptionSubjects
import CanonLaw.Stage4.SimpleOfficeNorms
import CanonLaw.Stage4.TimeComputation

-- CIC:193:p2@reconciled

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p2_early_fixed_grave_procedure
    (c : TenureRemovalCase) endTime (fixed : c.tenure = .fixed endTime)
    (early : c.decree.event.occurredAt.tick < endTime.tick)
    (grave : GraveCauseByCanon193p1 c)
    (procedure : PrescribedRemovalProcedureObservedByCanon193p1 c) :
    Canon193RemovalPrerequisite c :=
  .fixedEarly endTime fixed early grave procedure
#print axioms worker1_c193p2_early_fixed_grave_procedure

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p2_same_superior_valid_proper_law_cause
    (c : TenureRemovalCase) endTime (fixed : c.tenure = .fixed endTime)
    (early : c.decree.event.occurredAt.tick < endTime.tick)
    (superior : Canon624p3AppliesToRemovalByCanon193p2 c) law
    (applies : c.applicableProperRemovalLaw law c.decree.act.id c.decree.officeTenure c.decree.person c.decree.office c.decree.event.occurredAt)
    (cause : c.properLawRemovalCause law c.decree.act.id c.decree.officeTenure c.decree.person c.decree.office c.decree.event.occurredAt) :
    Canon193RemovalPrerequisite c :=
  .fixedCanon624Exception endTime fixed early (And.intro superior (Exists.intro law (And.intro applies cause)))
#print axioms worker1_c193p2_same_superior_valid_proper_law_cause

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p2_no_grave_and_no_same_proper_law_cause
    (c : TenureRemovalCase) endTime (fixed : c.tenure = .fixed endTime)
    (noGrave : Not (GraveCauseByCanon193p1 c))
    (noProper : Not (Canon624p3AllowsRemovalByCanon193p2 c)) :
    Not (Canon193RemovalPrerequisite c) := by
  intro route
  cases route with
  | indefinite actual _ _ => cases fixed.symm.trans actual
  | fixedEarly _ _ _ grave _ => exact noGrave grave
  | fixedCanon624Exception _ _ _ allowed => exact noProper allowed
  | discretionary actual _ _ _ => cases fixed.symm.trans actual
#print axioms worker1_c193p2_no_grave_and_no_same_proper_law_cause

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p2_missing_applicable_proper_law
    (c : TenureRemovalCase)
    (noLaw : forall law, Not (c.applicableProperRemovalLaw law c.decree.act.id c.decree.officeTenure c.decree.person c.decree.office c.decree.event.occurredAt)) :
    Not (Canon624p3AllowsRemovalByCanon193p2 c) := by
  intro route
  obtain ⟨law, applies, _⟩ := route.2
  exact noLaw law applies
#print axioms worker1_c193p2_missing_applicable_proper_law

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p2_endpoint_not_early_removal
    (c : TenureRemovalCase) endTime (fixed : c.tenure = .fixed endTime)
    (expired : endTime.tick <= c.decree.event.occurredAt.tick) :
    Not (Canon193RemovalPrerequisite c) := by
  intro route
  cases route with
  | indefinite actual _ _ => cases fixed.symm.trans actual
  | fixedEarly actualEnd actual early _ _ =>
      have eq : endTime = actualEnd := OfficeTenure.fixed.inj (fixed.symm.trans actual)
      rw [← eq] at early
      exact Nat.not_lt_of_ge expired early
  | fixedCanon624Exception actualEnd actual early _ =>
      have eq : endTime = actualEnd := OfficeTenure.fixed.inj (fixed.symm.trans actual)
      rw [← eq] at early
      exact Nat.not_lt_of_ge expired early
  | discretionary actual _ _ _ => cases fixed.symm.trans actual
#print axioms worker1_c193p2_endpoint_not_early_removal


-- CIC:193:p3@reconciled

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p3_lawful_grant_same_authority_just_cause
    (c : TenureRemovalCase) (discretionary : c.tenure = .atPrudentDiscretion)
    (grant : LawfulDiscretionaryGrantByCanon193p3 c)
    (judgment : SameAuthorityJudgmentByCanon193p3 c)
    (cause : JustCauseByCanon193p3 c) : Canon193RemovalPrerequisite c :=
  .discretionary discretionary grant judgment cause
#print axioms worker1_c193p3_lawful_grant_same_authority_just_cause

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p3_different_agents_can_exercise_same_authority
    (c : TenureRemovalCase) (discretionary : c.tenure = .atPrudentDiscretion)
    (_differentAgents : Not (c.grantor = c.decree.issuer))
    (_notGrave : Not (GraveCauseByCanon193p1 c))
    (grant : LawfulDiscretionaryGrantByCanon193p3 c)
    (judgment : SameAuthorityJudgmentByCanon193p3 c)
    (cause : JustCauseByCanon193p3 c) : Canon193RemovalPrerequisite c :=
  .discretionary discretionary grant judgment cause
#print axioms worker1_c193p3_different_agents_can_exercise_same_authority

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p3_no_same_authority_judgment_even_same_agent
    (c : TenureRemovalCase) (discretionary : c.tenure = .atPrudentDiscretion)
    (_sameAgent : c.grantor = c.decree.issuer)
    (missing : Not (SameAuthorityJudgmentByCanon193p3 c)) :
    Not (Canon193RemovalPrerequisite c) :=
  fun h => missing (discretionary_removal_requires_same_grantor_just_cause_and_law c discretionary h).2.1
#print axioms worker1_c193p3_no_same_authority_judgment_even_same_agent

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p3_no_law_authorizing_grant
    (c : TenureRemovalCase) (discretionary : c.tenure = .atPrudentDiscretion)
    (missing : forall law, Not (c.lawAuthorizesDiscretionaryGrant law c.decree.officeTenure c.discretionAuthority c.decree.person c.decree.office c.grantedAt)) :
    Not (Canon193RemovalPrerequisite c) := by
  intro h
  obtain ⟨law, authorized⟩ := (discretionary_removal_requires_same_grantor_just_cause_and_law c discretionary h).1.2.2
  exact missing law authorized
#print axioms worker1_c193p3_no_law_authorizing_grant

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c193p3_other_office_just_cause_is_insufficient
    (c : TenureRemovalCase) other (discretionary : c.tenure = .atPrudentDiscretion)
    (_other : c.justCauseForRemoval c.decree.act.id c.decree.officeTenure c.decree.person other c.decree.event.occurredAt)
    (missing : Not (JustCauseByCanon193p3 c)) :
    Not (Canon193RemovalPrerequisite c) :=
  fun h => missing (discretionary_removal_requires_same_grantor_just_cause_and_law c discretionary h).2.2
#print axioms worker1_c193p3_other_office_just_cause_is_insufficient


-- CIC:193:p4@reconciled

open CanonLaw.Stage4.OfficeRemoval CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c193p4_exact_written_notice_at_assessment
    (c : RemovalDecreeIntimationCase) (n : OfficeCommunication)
    (present : c.intimation.recognizedNotice n)
    (written : n.isWritten n.writtenNotice.id)
    (atTime : n.noticeEvent.occurredAt = c.decree.assessmentAt) :
    WrittenDecreeIntimationByCanon193p4 c := by
  refine ⟨ c.removalKind, n, present, written, ?_ ⟩
  rw [atTime, c.sameAssessment]
  exact Nat.le_refl _
#print axioms worker1_c193p4_exact_written_notice_at_assessment

open CanonLaw.Stage4.OfficeRemoval CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c193p4_exact_decree_and_intimation
    (c : RemovalDecreeIntimationCase)
    (competent : c.decree.competentForRemoval c.decree.issuer c.decree.officeTenure c.decree.office c.decree.event.occurredAt)
    (legitimate : c.decree.legitimatelyIssued c.decree.act.id)
    (notice : WrittenDecreeIntimationByCanon193p4 c) :
    DecreeRemovalPrerequisitesByCanon193p4 c := ⟨competent, legitimate, notice⟩
#print axioms worker1_c193p4_exact_decree_and_intimation

open CanonLaw.Stage4.OfficeRemoval CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c193p4_competent_legitimate_decree_without_notice_insufficient
    (c : RemovalDecreeIntimationCase)
    (_competent : c.decree.competentForRemoval c.decree.issuer c.decree.officeTenure c.decree.office c.decree.event.occurredAt)
    (_legitimate : c.decree.legitimatelyIssued c.decree.act.id)
    (absent : forall n, Not (c.intimation.recognizedNotice n)) :
    Not (DecreeRemovalPrerequisitesByCanon193p4 c) := by
  intro h
  exact (no_notice_prevents_transfer_or_removal_effect_route c.intimation absent) h.2.2.2
#print axioms worker1_c193p4_competent_legitimate_decree_without_notice_insufficient

open CanonLaw.Stage4.OfficeRemoval CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c193p4_only_oral_notice_insufficient
    (c : RemovalDecreeIntimationCase)
    (oral : forall n, c.intimation.recognizedNotice n -> Not (n.isWritten n.writtenNotice.id)) :
    Not (WrittenDecreeIntimationByCanon193p4 c) := by
  intro h
  obtain ⟨n, present, written, _⟩ := h.2
  exact oral n present written
#print axioms worker1_c193p4_only_oral_notice_insufficient

open CanonLaw.Stage4.OfficeRemoval CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c193p4_other_decree_intimation_cannot_be_recognized
    (c : RemovalDecreeIntimationCase) (n : OfficeCommunication)
    (other : Not (n.action.id = c.decree.act.id)) :
    Not (c.intimation.recognizedNotice n) := by
  intro h
  exact other ((c.intimation.noticeCoherent n h).1.trans c.sameDecree)
#print axioms worker1_c193p4_other_decree_intimation_cannot_be_recognized


-- CIC:194:p1@reconciled

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1_ground_in_identified_held_tenure_is_automatic
    (c : RemovalCase) route time (ground : RemovalGroundAt c route time) :
    RemovedByCanon194 c := ⟨route, time, ground⟩
#print axioms worker1_c194p1_ground_in_identified_held_tenure_is_automatic

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1_ground_before_tenure_not_removal
    (c : RemovalCase) route time (prior : time.tick < c.heldTime.tick) :
    Not (RemovalGroundAt c route time) :=
  fun h => Nat.not_le_of_gt prior h.1.1
#print axioms worker1_c194p1_ground_before_tenure_not_removal

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1_ground_after_assessment_not_removal_yet
    (c : RemovalCase) route time (later : c.assessmentTime.tick < time.tick) :
    Not (RemovalGroundAt c route time) :=
  fun h => Nat.not_le_of_gt later h.1.2.1
#print axioms worker1_c194p1_ground_after_assessment_not_removal_yet

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1_no_actual_same_tenure_holding_blocks_all_routes
    (c : RemovalCase)
    (absent : forall time, Not (c.tenureHeldImmediatelyBefore c.tenure c.person c.office time)) :
    Not (RemovedByCanon194 c) := by
  intro h
  obtain ⟨_, time, ground⟩ := h
  exact absent time ground.1.2.2
#print axioms worker1_c194p1_no_actual_same_tenure_holding_blocks_all_routes

open CanonLaw.Stage4.SimpleOfficeNorms CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c194p1_exact_tenure_link_to_c192
    (subject : RemovalSubjectCase) (c : RemovalCase)
    (person : c.person = subject.person) (office : c.office = subject.office)
    (facts : c.facts = subject.facts) (time : c.assessmentTime = subject.assessmentAt)
    (tenure : c.tenure = subject.officeTenure) (removed : RemovedByCanon194 c) :
    RemovalByCanon192 subject :=
  canon194_removal_supplies_canon192_law_route subject c person office facts time removed tenure
#print axioms worker1_c194p1_exact_tenure_link_to_c192


-- CIC:194:p1i1@reconciled

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i1_actual_loss_route_during_tenure
    (c : RemovalCase) time (held : HeldTenureAtRemovalGroundByCanon194 c time)
    (loss : ActualClericalStateLossByCanon194p1i1 c time) :
    RemovalGround c .clericalLoss := ⟨time, held, loss⟩
#print axioms worker1_c194p1i1_actual_loss_route_during_tenure

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i1_no_proved_loss_despite_absent_cleric_status
    (c : RemovalCase) time (_absentStatus : Not (c.facts.facts.hasStatus c.person .cleric time))
    (noLegalLoss : forall act event route, Not (c.legallyEffectiveClericalStateLoss act event c.person time route)) :
    Not (RemovalGroundAt c .clericalLoss time) := by
  intro h
  obtain ⟨act, _, _, lossEvent, route, _, _, _, _, _, _, _, legal⟩ := h.2
  exact noLegalLoss act lossEvent route legal
#print axioms worker1_c194p1i1_no_proved_loss_despite_absent_cleric_status

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i1_other_person_loss_cannot_supply_same_person
    (c : RemovalCase) time person act event route
    (_otherLoss : c.legallyEffectiveClericalStateLoss act event person time route)
    (missing : forall a e r, Not (c.legallyEffectiveClericalStateLoss a e c.person time r)) :
    Not (ActualClericalStateLossByCanon194p1i1 c time) := by
  intro h
  obtain ⟨a, _, _, lossEvent, r, _, _, _, _, _, _, _, legal⟩ := h
  exact missing a lossEvent r legal
#print axioms worker1_c194p1i1_other_person_loss_cannot_supply_same_person

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i1_actual_loss_does_not_require_c194_declaration
    (c : RemovalCase) (m : DeclarationModel) time
    (held : HeldTenureAtRemovalGroundByCanon194 c time)
    (loss : ActualClericalStateLossByCanon194p1i1 c time) :
    EnforceableUnderCanon194 m c .clericalLoss :=
  clerical_loss_needs_no_canon194_declaration m c ⟨time, held, loss⟩
#print axioms worker1_c194p1i1_actual_loss_does_not_require_c194_declaration


-- CIC:194:p1i2@reconciled

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i2_actual_public_faith_defection
    (c : RemovalCase) event time (held : HeldTenureAtRemovalGroundByCanon194 c time)
    (actual : c.facts.facts.eventOccurred event time)
    (publicity : c.actualDefectionPublic event c.person time)
    (faith : c.defectedFromCatholicFaith event c.person time) :
    RemovalGround c .publicDefection := ⟨time, held, event, actual, publicity, Or.inl faith⟩
#print axioms worker1_c194p1i2_actual_public_faith_defection

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i2_actual_public_communion_defection
    (c : RemovalCase) event time (held : HeldTenureAtRemovalGroundByCanon194 c time)
    (actual : c.facts.facts.eventOccurred event time)
    (publicity : c.actualDefectionPublic event c.person time)
    (communion : c.defectedFromChurchCommunion event c.person time) :
    RemovalGround c .publicDefection := ⟨time, held, event, actual, publicity, Or.inr communion⟩
#print axioms worker1_c194p1i2_actual_public_communion_defection

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i2_private_defection_not_ground
    (c : RemovalCase) event time
    (_defected : c.defectedFromCatholicFaith event c.person time)
    (noPublic : forall e, Not (c.actualDefectionPublic e c.person time)) :
    Not (RemovalGroundAt c .publicDefection time) := by
  intro h
  obtain ⟨e, _, publicity, _⟩ := h.2
  exact noPublic e publicity
#print axioms worker1_c194p1i2_private_defection_not_ground

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i2_publicity_and_defection_must_match_event
    (c : RemovalCase) time
    (unrelated : forall e, c.actualDefectionPublic e c.person time ->
      Not (Or (c.defectedFromCatholicFaith e c.person time) (c.defectedFromChurchCommunion e c.person time))) :
    Not (ActualPublicDefectionByCanon194p1i2 c time) := by
  intro h
  obtain ⟨e, _, publicity, defection⟩ := h
  exact unrelated e publicity defection
#print axioms worker1_c194p1i2_publicity_and_defection_must_match_event


-- CIC:194:p1i3@reconciled

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i3_civil_only_attempt_actual_cleric_and_tenure
    (c : RemovalCase) event time
    (attempt : c.attemptedMarriage c.person event) (civil : c.civilOnlyAttempt event)
    (cleric : c.facts.facts.hasStatus c.person .cleric time)
    (actual : c.facts.facts.eventOccurred event time)
    (held : HeldTenureAtRemovalGroundByCanon194 c time) : RemovedByCanon194 c :=
  civil_only_marriage_attempt_still_removes c event time attempt civil cleric actual held
#print axioms worker1_c194p1i3_civil_only_attempt_actual_cleric_and_tenure

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i3_general_attempt_no_civil_mode_requirement
    (c : RemovalCase) event time
    (_notCivil : Not (c.civilOnlyAttempt event))
    (attempt : c.attemptedMarriage c.person event)
    (cleric : c.facts.facts.hasStatus c.person .cleric time)
    (actual : c.facts.facts.eventOccurred event time)
    (held : HeldTenureAtRemovalGroundByCanon194 c time) : RemovalGround c .marriageAttempt :=
  ⟨time, held, event, attempt, cleric, actual⟩
#print axioms worker1_c194p1i3_general_attempt_no_civil_mode_requirement

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i3_not_cleric_at_attempt_cannot_trigger_route
    (c : RemovalCase) time (notCleric : Not (c.facts.facts.hasStatus c.person .cleric time)) :
    Not (RemovalGroundAt c .marriageAttempt time) := by
  intro h
  obtain ⟨_, _, cleric, _⟩ := h.2
  exact notCleric cleric
#print axioms worker1_c194p1i3_not_cleric_at_attempt_cannot_trigger_route

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p1i3_no_actual_attempt_event_cannot_trigger
    (c : RemovalCase) time
    (absent : forall event, c.attemptedMarriage c.person event -> Not (c.facts.facts.eventOccurred event time)) :
    Not (RemovalGroundAt c .marriageAttempt time) := by
  intro h
  obtain ⟨event, attempt, _, actual⟩ := h.2
  exact absent event attempt actual
#print axioms worker1_c194p1i3_no_actual_attempt_event_cannot_trigger


-- CIC:194:p2@reconciled

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p2_actual_declaration_of_same_removal_suffices_local_gate
    (m : DeclarationModel) (c : RemovalCase) (d : RemovalDeclaration)
    (ground : RemovalGround c .publicDefection)
    (declared : ActualDeclarationOfSameRemovalByCanon194p2 m c .publicDefection d) :
    EnforceableUnderCanon194 m c .publicDefection :=
  competent_declaration_enables_canon194_enforcement m c .publicDefection ground d declared
#print axioms worker1_c194p2_actual_declaration_of_same_removal_suffices_local_gate

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p2_automatic_marriage_attempt_without_declaration_not_enforceable
    (m : DeclarationModel) (c : RemovalCase)
    (ground : RemovalGround c .marriageAttempt)
    (absent : Not (HasCompetentDeclaration m c .marriageAttempt)) :
    And (RemovedByCanon194 c) (Not (EnforceableUnderCanon194 m c .marriageAttempt)) :=
  ⟨attempted_marriage_removes_by_law c ground, fun h => absent (attempted_marriage_enforcement_needs_declaration m c h)⟩
#print axioms worker1_c194p2_automatic_marriage_attempt_without_declaration_not_enforceable

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p2_old_tenure_declaration_not_same_removal
    (m : DeclarationModel) (c : RemovalCase) (d : RemovalDeclaration) route
    (different : Not (d.tenure = c.tenure)) :
    Not (ActualDeclarationOfSameRemovalByCanon194p2 m c route d) :=
  fun h => different h.2.2.2.1
#print axioms worker1_c194p2_old_tenure_declaration_not_same_removal

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p2_declaration_after_assessment_no_present_enforcement
    (m : DeclarationModel) (c : RemovalCase) (d : RemovalDeclaration) route
    (late : c.assessmentTime.tick < d.declaredAt.tick) :
    Not (ActualDeclarationOfSameRemovalByCanon194p2 m c route d) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, byAssessment, _⟩ := h
  exact Nat.not_le_of_gt late byAssessment
#print axioms worker1_c194p2_declaration_after_assessment_no_present_enforcement

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p2_no_actual_declaration_event_cannot_establish
    (m : DeclarationModel) (c : RemovalCase) (d : RemovalDeclaration) route
    (missing : Not (c.facts.facts.eventOccurred d.declarationEvent d.declaredAt)) :
    Not (ActualDeclarationOfSameRemovalByCanon194p2 m c route d) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, occurred, _, _, _, _⟩ := h
  exact missing occurred
#print axioms worker1_c194p2_no_actual_declaration_event_cannot_establish

open CanonLaw.Stage4.SimpleOfficeNorms in
 theorem worker1_c194p2_declared_event_must_be_actual_same_ground
    (m : DeclarationModel) (c : RemovalCase) (d : RemovalDeclaration)
    (route : d.route = .publicDefection)
    (missing : Not (ActualPublicDefectionEventByCanon194 c d.groundEvent d.groundTime)) :
    Not (ActualDeclarationOfSameRemovalByCanon194p2 m c .publicDefection d) := by
  intro h
  obtain ⟨_, _, _, _, _, ground, _, _, _, _, _, _⟩ := h
  have exactGround := ground.2
  rw [route] at exactGround
  exact missing exactGround
#print axioms worker1_c194p2_declared_event_must_be_actual_same_ground


-- CIC:195:main@reconciled

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c195_actual_decree_support_duty_without_arrangement
    (c : RemovedHolderSupportCase)
    (actual : ActualDecreeRemovalByCanon195 c) (support : SupportingOfficeByCanon195 c)
    (survey : c.otherProvisionSurveyComplete) (noOther : Not (OtherSupportProvisionByCanon195 c))
    (_absent : forall arrangement duration, Not (c.supportArranged arrangement c.removal.decree.issuer c.removal.decree.person c.removalEffect.id duration)) :
    DutyToArrangeSupportByCanon195 c := ⟨actual, support, survey, noOther⟩
#print axioms worker1_c195_actual_decree_support_duty_without_arrangement

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c195_issued_decree_without_effect_no_duty
    (c : RemovedHolderSupportCase)
    (_issued : c.removal.decree.legitimatelyIssued c.removal.decree.act.id)
    (noEffect : Not (c.legallyRemovedByDecree c.removalEffect.id c.removal.decree.act.id c.removal.decree.officeTenure c.removal.decree.person c.removal.decree.office)) :
    Not (DutyToArrangeSupportByCanon195 c) :=
  fun duty => noEffect duty.1.2.2.2
#print axioms worker1_c195_issued_decree_without_effect_no_duty

open CanonLaw.Stage4.OfficeRemoval CanonLaw.Stage4.OfficeNoticeAndEmeritus in
 theorem worker1_c195_no_written_intimation_at_effect_no_duty
    (c : RemovedHolderSupportCase)
    (missing : Not (WrittenEffectPrerequisiteAt c.removal.intimation c.removalEffect.occurredAt)) :
    Not (DutyToArrangeSupportByCanon195 c) :=
  fun duty => missing duty.1.2.2.1
#print axioms worker1_c195_no_written_intimation_at_effect_no_duty

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c195_actually_otherwise_provided_blocks_default
    (c : RemovedHolderSupportCase) (other : OtherSupportProvisionByCanon195 c) :
    Not (DutyToArrangeSupportByCanon195 c) :=
  other_support_provision_blocks_default_canon195_route c other
#print axioms worker1_c195_actually_otherwise_provided_blocks_default

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c195_incomplete_other_support_survey_no_default
    (c : RemovedHolderSupportCase) (unknown : Not c.otherProvisionSurveyComplete) :
    Not (DutyToArrangeSupportByCanon195 c) := fun h => unknown h.2.2.1
#print axioms worker1_c195_incomplete_other_support_survey_no_default

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c195_same_authority_actual_suitable_plan
    (c : RemovedHolderSupportCase) duration
    (duty : DutyToArrangeSupportByCanon195 c)
    (suitable : c.suitableDuration c.removal.decree.person c.removalEffect.id duration)
    arrangement event time
    (linked : c.removal.decree.facts.actEvent arrangement = some event)
    (actual : c.removal.decree.facts.facts.eventOccurred event time)
    (byAssessment : time.tick <= c.removal.decree.assessmentAt.tick)
    (provided : c.supportArranged arrangement c.removal.decree.issuer c.removal.decree.person c.removalEffect.id duration) :
    SuitableSupportPlanByCanon195 c duration := ⟨duty, suitable, arrangement, event, time, linked, actual, byAssessment, provided⟩
#print axioms worker1_c195_same_authority_actual_suitable_plan

open CanonLaw.Stage4.OfficeRemoval in
 theorem worker1_c195_other_authority_arrangement_not_fulfillment
    (c : RemovedHolderSupportCase) duration
    (none : forall arrangement, Not (c.supportArranged arrangement c.removal.decree.issuer c.removal.decree.person c.removalEffect.id duration)) :
    Not (SuitableSupportPlanByCanon195 c duration) := by
  intro plan
  obtain ⟨act, _, _, _, _, _, arranged⟩ := plan.2.2
  exact none act arranged
#print axioms worker1_c195_other_authority_arrangement_not_fulfillment


-- CIC:196:p1@reconciled

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p1_prospective_lawful_prerequisite_no_actual_instrument_required
    (c : PenalDeprivationCase)
    (norm : c.penalNormAppliesToDelict c.penalLaw c.delict.id c.holder c.delictEvent.occurredAt c.proposedAt)
    (delict : c.legalDelictEstablished c.penalLaw c.delict.id c.holder c.proposedAt)
    (penalty : c.prescribedByPenalLaw c.penalLaw c.delict.id c.proposedDeprivation c.tenure c.holder c.office c.mode c.proposedAt)
    (competent : c.competentToDeprive c.authority c.tenure c.office c.proposedAt)
    (survey : c.proceduralSurveyComplete)
    (procedure : forall law, c.proceduralNormApplies law c.delict.id c.proposedDeprivation c.mode c.proposedAt ->
      c.penalProcedureObserved law c.proposedDeprivation c.authority c.proposedAt) :
    DeprivationPermittedByCanon196p1 c := ⟨norm, delict, penalty, competent, survey, procedure⟩
#print axioms worker1_c196p1_prospective_lawful_prerequisite_no_actual_instrument_required

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p1_norm_without_proven_delict_insufficient
    (c : PenalDeprivationCase)
    (_norm : c.penalNormAppliesToDelict c.penalLaw c.delict.id c.holder c.delictEvent.occurredAt c.proposedAt)
    (missing : Not (c.legalDelictEstablished c.penalLaw c.delict.id c.holder c.proposedAt)) :
    Not (DeprivationPermittedByCanon196p1 c) := fun h => missing h.2.1
#print axioms worker1_c196p1_norm_without_proven_delict_insufficient

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p1_other_office_penalty_not_exact_prerequisite
    (c : PenalDeprivationCase) other
    (_other : c.prescribedByPenalLaw c.penalLaw c.delict.id c.proposedDeprivation c.tenure c.holder other c.mode c.proposedAt)
    (missing : Not (c.prescribedByPenalLaw c.penalLaw c.delict.id c.proposedDeprivation c.tenure c.holder c.office c.mode c.proposedAt)) :
    Not (DeprivationPermittedByCanon196p1 c) := fun h => missing h.2.2.1
#print axioms worker1_c196p1_other_office_penalty_not_exact_prerequisite

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p1_no_authority_over_tenure_no_permission
    (c : PenalDeprivationCase)
    (missing : Not (c.competentToDeprive c.authority c.tenure c.office c.proposedAt)) :
    Not (DeprivationPermittedByCanon196p1 c) := fun h => missing h.2.2.2.1
#print axioms worker1_c196p1_no_authority_over_tenure_no_permission

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p1_missing_applicable_procedure_no_permission
    (c : PenalDeprivationCase) law
    (applies : c.proceduralNormApplies law c.delict.id c.proposedDeprivation c.mode c.proposedAt)
    (missing : Not (c.penalProcedureObserved law c.proposedDeprivation c.authority c.proposedAt)) :
    Not (DeprivationPermittedByCanon196p1 c) := fun h => missing (h.2.2.2.2.2 law applies)
#print axioms worker1_c196p1_missing_applicable_procedure_no_permission


-- CIC:196:p2@reconciled

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p2_actual_event_complete_rules_no_suspensive_challenge
    (c : PenalOfficeDeprivation) event time
    (permitted : DeprivationPermittedByCanon196p1 c.toPenalDeprivationCase)
    (occurred : c.facts.facts.eventOccurred event time)
    (chronological : c.sentenceEvent.occurredAt.tick <= time.tick)
    (sameEffect : c.effectEventFor event c.sentence.id c.tenure c.holder c.office)
    (survey : c.effectNormSurveyComplete time)
    (rules : forall law, c.penalEffectNormApplies law c.sentence.id c.tenure c.mode time ->
      c.penalEffectNormSatisfied law c.sentence.id event time)
    (challengeSurvey : c.challengeSurveyComplete time)
    (noSuspension : Not (HasSuspensiveChallengeByCanon196p2 c time)) :
    ActualPenalDeprivationEffectAt c event time :=
  ⟨permitted, occurred, chronological, sameEffect, survey, rules, challengeSurvey, noSuspension⟩
#print axioms worker1_c196p2_actual_event_complete_rules_no_suspensive_challenge

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p2_before_penal_sentence_no_legal_effect
    (c : PenalOfficeDeprivation) event time
    (tooSoon : time.tick < c.sentenceEvent.occurredAt.tick) :
    Not (ActualPenalDeprivationEffectAt c event time) := fun h => Nat.not_le_of_gt tooSoon h.2.2.1
#print axioms worker1_c196p2_before_penal_sentence_no_legal_effect

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p2_missing_governing_penal_effect_rule
    (c : PenalOfficeDeprivation) event time law
    (applies : c.penalEffectNormApplies law c.sentence.id c.tenure c.mode time)
    (missing : Not (c.penalEffectNormSatisfied law c.sentence.id event time)) :
    Not (ActualPenalDeprivationEffectAt c event time) := by
  intro h
  obtain ⟨_, _, _, _, _, rules, _, _⟩ := h
  exact missing (rules law applies)
#print axioms worker1_c196p2_missing_governing_penal_effect_rule

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p2_actual_suspensive_challenge_blocks_same_instrument_effect
    (c : PenalOfficeDeprivation) event time
    (suspension : HasSuspensiveChallengeByCanon196p2 c time) :
    Not (ActualPenalDeprivationEffectAt c event time) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, noSuspension⟩ := h
  exact noSuspension suspension
#print axioms worker1_c196p2_actual_suspensive_challenge_blocks_same_instrument_effect

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p2_historical_event_at_query_endpoint
    (c : PenalOfficeDeprivation) event time (actual : ActualPenalDeprivationEffectAt c event time) :
    EffectByCanon196p2 c time := ⟨event, time, actual, Nat.le_refl _⟩
#print axioms worker1_c196p2_historical_event_at_query_endpoint

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p2_historical_event_by_later_query
    (c : PenalOfficeDeprivation) earlier later
    (effect : EffectByCanon196p2 c earlier) (order : earlier.tick <= later.tick) :
    EffectByCanon196p2 c later := penal_deprivation_effect_recorded_by_later_time c earlier later effect order
#print axioms worker1_c196p2_historical_event_by_later_query

open CanonLaw.Stage4.OfficeLossRoutes in
 theorem worker1_c196p2_actual_effect_must_be_same_loss_event
    (c : PenalOfficeDeprivation) event time
    (missing : Not (c.effectEventFor event c.sentence.id c.tenure c.holder c.office)) :
    Not (ActualPenalDeprivationEffectAt c event time) := fun h => missing h.2.2.2.1
#print axioms worker1_c196p2_actual_effect_must_be_same_loss_event


-- CIC:197:main@reconciled

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c197_applicable_versioned_civil_rule_with_no_exception
    (c : PrescriptionSubjectCase) effect law
    (applicable : ApplicableCivilPrescriptionRuleByCanon197 c law effect)
    (survey : c.exceptionSurveyComplete)
    (noOther : forall version, Not (c.canonicalException version c.object effect c.interval c.claimant))
    (notExcluded : Not (ExcludedByCanon199 c))
    (shape : CivilEffectMatchesObjectByCanon197 c effect)
    (reviewed : VisitationObedienceScopeReviewedByCanon199 c) :
    ReceivesCivilPrescriptionByCanon197 c effect := ⟨⟨law, applicable⟩, survey, noOther, notExcluded, shape, reviewed⟩
#print axioms worker1_c197_applicable_versioned_civil_rule_with_no_exception

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c197_visitation_right_not_categorically_blocked
    (c : PrescriptionSubjectCase) right law (object : c.object = .visitationRight right)
    (claimed : c.claimedEffect = .loseRight)
    (applicable : ApplicableCivilPrescriptionRuleByCanon197 c law .loseRight)
    (survey : c.exceptionSurveyComplete)
    (noOther : forall version, Not (c.canonicalException version c.object .loseRight c.interval c.claimant))
    (notExcluded : Not (ExcludedByCanon199 c))
    (reviewed : VisitationObedienceScopeReviewedByCanon199 c) :
    ReceivesCivilPrescriptionByCanon197 c .loseRight := by
  refine ⟨⟨law, applicable⟩, survey, noOther, notExcluded, ?_, reviewed⟩
  simp [CivilEffectMatchesObjectByCanon197, object, claimed]
#print axioms worker1_c197_visitation_right_not_categorically_blocked

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c197_obligation_release_matches_not_acquisition
    (c : PrescriptionSubjectCase) id (object : c.object = .obligation id)
    (claimed : c.claimedEffect = .releasedFromObligation) :
    And (CivilEffectMatchesObjectByCanon197 c .releasedFromObligation)
      (Not (CivilEffectMatchesObjectByCanon197 c .acquireRight)) := by
  simp [CivilEffectMatchesObjectByCanon197, object, claimed]
#print axioms worker1_c197_obligation_release_matches_not_acquisition

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c197_invalid_nation_no_reception
    (c : PrescriptionSubjectCase) effect
    (missing : Not (c.nationGoverns c.nation c.object c.interval c.claimant)) :
    Not (ReceivesCivilPrescriptionByCanon197 c effect) := by
  intro h
  obtain ⟨_, applicable⟩ := h.1
  exact missing applicable.1
#print axioms worker1_c197_invalid_nation_no_reception

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c197_same_version_rule_conditions_not_automatic
    (c : PrescriptionSubjectCase) effect
    (_received : ReceivesCivilPrescriptionByCanon197 c effect)
    (unfulfilled : forall law, Not (c.civilRequirementsMet law c.nation c.object effect c.interval c.claimant)) :
    Not (CivilRequirementsForReceivedPrescriptionByCanon197 c effect) := by
  intro h
  obtain ⟨law, _, met⟩ := h.2
  exact unfulfilled law met
#print axioms worker1_c197_same_version_rule_conditions_not_automatic

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c197_effect_specific_canonical_exception
    (c : PrescriptionSubjectCase) effect version
    (excepted : c.canonicalException version c.object effect c.interval c.claimant) :
    Not (ReceivesCivilPrescriptionByCanon197 c effect) :=
  identified_canonical_exception_blocks_civil_reception c effect version excepted
#print axioms worker1_c197_effect_specific_canonical_exception


-- CIC:198:main@reconciled

open CanonLaw.Stage4.PrescriptionGoodFaith CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c198_civil_requirements_and_good_faith_throughout
    (c : GoodFaithCase)
    (civil : CivilRequirementsForReceivedPrescriptionByCanon197 c.prescription c.effect)
    (faith : GoodFaithThroughoutByCanon198 c) :
    OrdinaryPrescriptionPrerequisitesByCanon198 c := ⟨civil, faith⟩
#print axioms worker1_c198_civil_requirements_and_good_faith_throughout

open CanonLaw.Stage4.PrescriptionGoodFaith in
 theorem worker1_c198_bad_faith_at_exact_endpoint_blocks_ordinary
    (c : GoodFaithCase)
    (bad : Not (c.goodFaithAt c.prescription.claimant c.prescription.object c.prescription.interval.finish)) :
    Not (OrdinaryPrescriptionPrerequisitesByCanon198 c) :=
  one_bad_faith_instant_defeats_ordinary_validity c c.prescription.interval.finish c.prescription.interval.ordered (Nat.le_refl _) bad
#print axioms worker1_c198_bad_faith_at_exact_endpoint_blocks_ordinary

open CanonLaw.Stage4.PrescriptionGoodFaith in
 theorem worker1_c198_bad_faith_at_exact_start_blocks_ordinary
    (c : GoodFaithCase)
    (bad : Not (c.goodFaithAt c.prescription.claimant c.prescription.object c.prescription.interval.start)) :
    Not (OrdinaryPrescriptionPrerequisitesByCanon198 c) :=
  one_bad_faith_instant_defeats_ordinary_validity c c.prescription.interval.start (Nat.le_refl _) c.prescription.interval.ordered bad
#print axioms worker1_c198_bad_faith_at_exact_start_blocks_ordinary

open CanonLaw.Stage4.PrescriptionGoodFaith CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c198_good_faith_without_actual_civil_requirements_not_validity_ground
    (c : GoodFaithCase) (_faith : GoodFaithThroughoutByCanon198 c)
    (missing : Not (CivilRequirementsForReceivedPrescriptionByCanon197 c.prescription c.effect)) :
    Not (OrdinaryPrescriptionPrerequisitesByCanon198 c) := fun h => missing h.1
#print axioms worker1_c198_good_faith_without_actual_civil_requirements_not_validity_ground

open CanonLaw.Stage4.PrescriptionGoodFaith in
 theorem worker1_c198_reserved_criminal_action_requires_exact_penal_conditions
    (c : Canon1362CriminalActionPrescriptionCase)
    (applicable : c.applicableCanon1362 c.ruleVersion c.criminalAction c.delict c.accused c.requiredPeriod)
    (met : c.penalPrescriptionRequirementsMet c.ruleVersion c.criminalAction c.delict c.accused c.requiredPeriod) :
    ReservedCanon1362PrescriptionByCanon198 c := ⟨applicable, met⟩
#print axioms worker1_c198_reserved_criminal_action_requires_exact_penal_conditions

open CanonLaw.Stage4.PrescriptionGoodFaith in
 theorem worker1_c198_reserved_criminal_action_unfulfilled_not_prescribed
    (c : Canon1362CriminalActionPrescriptionCase)
    (_applicable : c.applicableCanon1362 c.ruleVersion c.criminalAction c.delict c.accused c.requiredPeriod)
    (missing : Not (c.penalPrescriptionRequirementsMet c.ruleVersion c.criminalAction c.delict c.accused c.requiredPeriod)) :
    Not (ReservedCanon1362PrescriptionByCanon198 c) := fun h => missing h.2
#print axioms worker1_c198_reserved_criminal_action_unfulfilled_not_prescribed


-- CIC:199:main@reconciled

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199_alias_of_excluded_boundary_blocks_prescription
    (c : PrescriptionSubjectCase) boundary a b effect
    (same : c.sameLegalPrescriptionObject c.object (.territorialBoundary boundary a b) c.claimant c.interval)
    (certain : CertainEcclesiasticalBoundaryByCanon199 c boundary a b) :
    Not (ReceivesCivilPrescriptionByCanon197 c effect) :=
  c199_exclusion_blocks_civil_prescription c effect (.territorialBoundary boundary a b (Or.inr same) certain)
#print axioms worker1_c199_alias_of_excluded_boundary_blocks_prescription

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199_unrelated_class_not_same_identified_object
    (c : PrescriptionSubjectCase) other
    (different : Not (c.object = other))
    (noAlias : Not (c.sameLegalPrescriptionObject c.object other c.claimant c.interval)) :
    Not (IdentifiedPrescriptionObjectByCanon199 c other) := by
  intro h
  cases h with
  | inl eq => exact different eq
  | inr alias => exact noAlias alias
#print axioms worker1_c199_unrelated_class_not_same_identified_object

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199_any_exclusion_blocks_actual_civil_prerequisites
    (c : PrescriptionSubjectCase) effect (excluded : ExcludedByCanon199 c) :
    Not (CivilRequirementsForReceivedPrescriptionByCanon197 c effect) :=
  fun h => c199_exclusion_blocks_civil_prescription c effect excluded h.1
#print axioms worker1_c199_any_exclusion_blocks_actual_civil_prerequisites

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199_direct_object_identified
    (c : PrescriptionSubjectCase) : IdentifiedPrescriptionObjectByCanon199 c c.object :=
  Or.inl rfl
#print axioms worker1_c199_direct_object_identified


-- CIC:199:maini1@reconciled

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n1_natural_law_right_excluded
    (c : PrescriptionSubjectCase) right (object : c.object = .subjectiveRight right)
    (natural : c.divineNatural (.subjectiveRight right)) :
    ExcludedByCanon199 c :=
  .divineNatural (.subjectiveRight right) (Or.inl object) True.intro natural
#print axioms worker1_c199n1_natural_law_right_excluded

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n1_positive_divine_law_obligation_excluded
    (c : PrescriptionSubjectCase) duty (object : c.object = .obligation duty)
    (positive : c.divinePositive (.obligation duty)) :
    ExcludedByCanon199 c :=
  .divinePositive (.obligation duty) (Or.inl object) True.intro positive
#print axioms worker1_c199n1_positive_divine_law_obligation_excluded

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n1_specialist_office_label_needs_right_classification
    (c : PrescriptionSubjectCase) office
    (missing : Not (c.classifiedAsSubjectiveRight (.officeProvision office) c.claimant c.interval)) :
    Not (RightOrObligationByCanon199 c (.officeProvision office)) := missing
#print axioms worker1_c199n1_specialist_office_label_needs_right_classification

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n1_divine_right_alias_same_legal_object
    (c : PrescriptionSubjectCase) id
    (same : c.sameLegalPrescriptionObject c.object (.subjectiveRight id) c.claimant c.interval)
    (divine : c.divinePositive (.subjectiveRight id)) :
    Not (ReceivesCivilPrescriptionByCanon197 c .acquireRight) :=
  c199_exclusion_blocks_civil_prescription c .acquireRight
    (.divinePositive (.subjectiveRight id) (Or.inr same) True.intro divine)
#print axioms worker1_c199n1_divine_right_alias_same_legal_object


-- CIC:199:maini2@reconciled

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n2_sole_apostolic_route_excludes_same_right
    (c : PrescriptionSubjectCase) right (identified : IdentifiedRightByCanon199 c right)
    (privilege : c.apostolicPrivilegeCanConfer right c.interval)
    (survey : c.acquisitionRouteSurveyComplete right c.interval)
    (noOther : Not (c.otherAcquisitionRouteAvailable right c.interval)) :
    ExcludedByCanon199 c := .apostolicPrivilege right identified ⟨privilege, survey, noOther⟩
#print axioms worker1_c199n2_sole_apostolic_route_excludes_same_right

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n2_visitation_right_id_recognized_without_extra_alias
    (c : PrescriptionSubjectCase) right (ident : c.object = .visitationRight right) :
    IdentifiedRightByCanon199 c right := Or.inr (Or.inl ident)
#print axioms worker1_c199n2_visitation_right_id_recognized_without_extra_alias

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n2_actual_alternative_defeats_sole_privilege
    (c : PrescriptionSubjectCase) right
    (alternative : c.otherAcquisitionRouteAvailable right c.interval) :
    Not (ObtainableOnlyByApostolicPrivilegeByCanon199 c right) :=
  fun h => h.2.2 alternative
#print axioms worker1_c199n2_actual_alternative_defeats_sole_privilege

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n2_unknown_route_survey_no_sole_privilege
    (c : PrescriptionSubjectCase) right
    (unknown : Not (c.acquisitionRouteSurveyComplete right c.interval)) :
    Not (ObtainableOnlyByApostolicPrivilegeByCanon199 c right) :=
  fun h => unknown h.2.1
#print axioms worker1_c199n2_unknown_route_survey_no_sole_privilege

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n2_no_legal_privilege_route_not_sole_privilege
    (c : PrescriptionSubjectCase) right
    (notAvailable : Not (c.apostolicPrivilegeCanConfer right c.interval)) :
    Not (ObtainableOnlyByApostolicPrivilegeByCanon199 c right) :=
  fun h => notAvailable h.1
#print axioms worker1_c199n2_no_legal_privilege_route_not_sole_privilege


-- CIC:199:maini3@reconciled

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n3_direct_spiritual_right_excluded
    (c : PrescriptionSubjectCase) right
    (identified : IdentifiedPrescriptionObjectByCanon199 c (.subjectiveRight right))
    (direct : c.directlyRegardsSpiritualLifeOfFaithful (.subjectiveRight right) c.interval) :
    ExcludedByCanon199 c := .spiritualLife _ identified ⟨True.intro, direct⟩
#print axioms worker1_c199n3_direct_spiritual_right_excluded

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n3_direct_spiritual_obligation_excluded
    (c : PrescriptionSubjectCase) duty
    (identified : IdentifiedPrescriptionObjectByCanon199 c (.obligation duty))
    (direct : c.directlyRegardsSpiritualLifeOfFaithful (.obligation duty) c.interval) :
    ExcludedByCanon199 c := .spiritualLife _ identified ⟨True.intro, direct⟩
#print axioms worker1_c199n3_direct_spiritual_obligation_excluded

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n3_no_direct_faithful_spiritual_bearing_no_n3_class
    (c : PrescriptionSubjectCase) object
    (missing : Not (c.directlyRegardsSpiritualLifeOfFaithful object c.interval)) :
    Not (DirectSpiritualLifeRightOrObligationByCanon199 c object) :=
  fun h => missing h.2
#print axioms worker1_c199n3_no_direct_faithful_spiritual_bearing_no_n3_class

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n3_specialist_label_without_right_or_obligation
    (c : PrescriptionSubjectCase) object
    (_direct : c.directlyRegardsSpiritualLifeOfFaithful object c.interval)
    (missing : Not (RightOrObligationByCanon199 c object)) :
    Not (DirectSpiritualLifeRightOrObligationByCanon199 c object) :=
  fun h => missing h.1
#print axioms worker1_c199n3_specialist_label_without_right_or_obligation


-- CIC:199:maini4@reconciled

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n4_certain_undoubted_ecclesiastical_boundary_excluded
    (c : PrescriptionSubjectCase) boundary a b
    (identified : IdentifiedPrescriptionObjectByCanon199 c (.territorialBoundary boundary a b))
    (ecclesiastical : c.boundaryOfEcclesiasticalCircumscription boundary a b c.interval)
    (certain : c.boundaryCertain boundary a b c.interval)
    (undoubted : c.boundaryUndoubted boundary a b c.interval) :
    ExcludedByCanon199 c := .territorialBoundary boundary a b identified ⟨ecclesiastical, certain, undoubted⟩
#print axioms worker1_c199n4_certain_undoubted_ecclesiastical_boundary_excluded

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n4_civil_boundary_not_ecclesiastical_class
    (c : PrescriptionSubjectCase) boundary a b
    (missing : Not (c.boundaryOfEcclesiasticalCircumscription boundary a b c.interval)) :
    Not (CertainEcclesiasticalBoundaryByCanon199 c boundary a b) := fun h => missing h.1
#print axioms worker1_c199n4_civil_boundary_not_ecclesiastical_class

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n4_certain_but_doubted_boundary_not_n4_class
    (c : PrescriptionSubjectCase) boundary a b
    (_certain : c.boundaryCertain boundary a b c.interval)
    (doubted : Not (c.boundaryUndoubted boundary a b c.interval)) :
    Not (CertainEcclesiasticalBoundaryByCanon199 c boundary a b) := fun h => doubted h.2.2
#print axioms worker1_c199n4_certain_but_doubted_boundary_not_n4_class

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n4_other_boundary_segment_not_certainty_for_this_one
    (c : PrescriptionSubjectCase) boundary other a b
    (_other : c.boundaryCertain other a b c.interval)
    (missing : Not (c.boundaryCertain boundary a b c.interval)) :
    Not (CertainEcclesiasticalBoundaryByCanon199 c boundary a b) := fun h => missing h.2.1
#print axioms worker1_c199n4_other_boundary_segment_not_certainty_for_this_one


-- CIC:199:maini5@reconciled

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n5_offering_without_mass_obligation_excluded
    (c : PrescriptionSubjectCase) id
    (identified : IdentifiedPrescriptionObjectByCanon199 c (.massOffering id))
    (actual : c.actualMassOffering id c.interval)
    (_noObligation : forall duty, Not (c.actualMassObligation duty c.interval)) :
    ExcludedByCanon199 c := .massOffering id identified actual
#print axioms worker1_c199n5_offering_without_mass_obligation_excluded

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n5_mass_obligation_without_offering_excluded
    (c : PrescriptionSubjectCase) duty
    (identified : IdentifiedPrescriptionObjectByCanon199 c (.massObligation duty))
    (actual : c.actualMassObligation duty c.interval)
    (_noOffering : forall id, Not (c.actualMassOffering id c.interval)) :
    ExcludedByCanon199 c := .massObligation duty identified actual
#print axioms worker1_c199n5_mass_obligation_without_offering_excluded

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n5_generic_obligation_same_mass_obligation_excludes_civil_release
    (c : PrescriptionSubjectCase) duty
    (same : c.sameLegalPrescriptionObject c.object (.massObligation duty) c.claimant c.interval)
    (actual : c.actualMassObligation duty c.interval) :
    Not (ReceivesCivilPrescriptionByCanon197 c .releasedFromObligation) :=
  c199_exclusion_blocks_civil_prescription c .releasedFromObligation (.massObligation duty (Or.inr same) actual)
#print axioms worker1_c199n5_generic_obligation_same_mass_obligation_excludes_civil_release

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n5_unclassified_offering_not_automatically_obligation
    (c : PrescriptionSubjectCase) id (object : c.object = .massOffering id)
    (missing : Not (c.classifiedAsObligation c.object c.claimant c.interval)) :
    Not (CivilEffectMatchesObjectByCanon197 c .releasedFromObligation) := by
  intro h
  have shaped := h.2
  simp [object] at shaped
  rw [object] at missing
  exact missing shaped
#print axioms worker1_c199n5_unclassified_offering_not_automatically_obligation


-- CIC:199:maini6@reconciled

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n6_office_legal_sacred_order_exercise_requirements_exclude
    (c : PrescriptionSubjectCase) office law
    (identified : IdentifiedPrescriptionObjectByCanon199 c (.officeProvision office))
    (ecclesiastical : c.ecclesiasticalOffice office c.interval)
    (applies : c.officeProvisionNormApplies law office c.interval)
    (requires : c.sacredOrderExerciseRequiredByLaw law office c.interval) :
    ExcludedByCanon199 c := .sacredOrderOffice office identified ⟨ecclesiastical, law, applies, requires⟩
#print axioms worker1_c199n6_office_legal_sacred_order_exercise_requirements_exclude

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n6_no_ecclesiastical_office_no_n6_class
    (c : PrescriptionSubjectCase) office
    (missing : Not (c.ecclesiasticalOffice office c.interval)) :
    Not (SacredOrderExerciseOfficeByCanon199 c office) := fun h => missing h.1
#print axioms worker1_c199n6_no_ecclesiastical_office_no_n6_class

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n6_other_office_norm_not_requirement_here
    (c : PrescriptionSubjectCase) office other law
    (_other : c.sacredOrderExerciseRequiredByLaw law other c.interval)
    (missing : forall v, c.officeProvisionNormApplies v office c.interval ->
      Not (c.sacredOrderExerciseRequiredByLaw v office c.interval)) :
    Not (SacredOrderExerciseOfficeByCanon199 c office) := by
  intro h
  obtain ⟨v, applies, requires⟩ := h.2
  exact missing v applies requires
#print axioms worker1_c199n6_other_office_norm_not_requirement_here

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n6_requirement_absent_applicable_norm_not_enough
    (c : PrescriptionSubjectCase) office
    (missing : forall law, Not (c.officeProvisionNormApplies law office c.interval)) :
    Not (SacredOrderExerciseOfficeByCanon199 c office) := by
  intro h
  obtain ⟨law, applies, _⟩ := h.2
  exact missing law applies
#print axioms worker1_c199n6_requirement_absent_applicable_norm_not_enough


-- CIC:199:maini7@reconciled

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_joint_visitation_both_consequences
    (c : PrescriptionSubjectCase) right person
    (reading : c.visitationObedienceReading = .jointConsequences)
    (affected : c.faithfulAffectedByPrescription (.visitationRight right) c.claimedEffect person c.interval)
    (review : c.ecclesiasticalAuthorityScopeReviewed (.visitationRight right) c.claimedEffect person c.interval)
    (noVisit : NoVisitationAuthorityAfterPrescriptionByCanon199 c (.visitationRight right) person)
    (noObey : NoObedienceAuthorityAfterPrescriptionByCanon199 c (.visitationRight right) person) :
    VisitationExclusionByCanon199 c right := by
  refine ⟨person, affected, review, ?_⟩
  rw [reading]
  exact ⟨noVisit, noObey⟩
#print axioms worker1_c199n7_joint_visitation_both_consequences

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_joint_visitation_ongoing_subjection_prevents_joint
    (c : PrescriptionSubjectCase) right
    (reading : c.visitationObedienceReading = .jointConsequences)
    (remains : forall p, Exists (fun authority =>
      c.obedienceAuthorityAfterPrescription (.visitationRight right) c.claimedEffect p authority c.interval)) :
    Not (VisitationExclusionByCanon199 c right) := by
  intro h
  obtain ⟨p, _, _, outcome⟩ := h
  rw [reading] at outcome
  obtain ⟨authority, stillSubordinate⟩ := remains p
  exact outcome.2 authority stillSubordinate
#print axioms worker1_c199n7_joint_visitation_ongoing_subjection_prevents_joint

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_corresponding_visitation_exclusion_even_subjection_remains
    (c : PrescriptionSubjectCase) right person authority
    (reading : c.visitationObedienceReading = .correspondingConsequence)
    (affected : c.faithfulAffectedByPrescription (.visitationRight right) c.claimedEffect person c.interval)
    (review : c.ecclesiasticalAuthorityScopeReviewed (.visitationRight right) c.claimedEffect person c.interval)
    (noVisit : NoVisitationAuthorityAfterPrescriptionByCanon199 c (.visitationRight right) person)
    (_remains : c.obedienceAuthorityAfterPrescription (.visitationRight right) c.claimedEffect person authority c.interval) :
    VisitationExclusionByCanon199 c right := by
  refine ⟨person, affected, review, ?_⟩
  rw [reading]
  exact noVisit
#print axioms worker1_c199n7_corresponding_visitation_exclusion_even_subjection_remains

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_corresponding_visitation_transfer_not_total_loss
    (c : PrescriptionSubjectCase) right
    (reading : c.visitationObedienceReading = .correspondingConsequence)
    (remains : forall p, Exists (fun authority =>
      c.visitationAuthorityAfterPrescription (.visitationRight right) c.claimedEffect p authority c.interval)) :
    Not (VisitationExclusionByCanon199 c right) := by
  intro h
  obtain ⟨p, _, _, outcome⟩ := h
  rw [reading] at outcome
  obtain ⟨authority, canVisit⟩ := remains p
  exact outcome authority canVisit
#print axioms worker1_c199n7_corresponding_visitation_transfer_not_total_loss

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_joint_obedience_both_consequences
    (c : PrescriptionSubjectCase) duty person
    (reading : c.visitationObedienceReading = .jointConsequences)
    (affected : c.faithfulAffectedByPrescription (.obedienceDuty duty) c.claimedEffect person c.interval)
    (review : c.ecclesiasticalAuthorityScopeReviewed (.obedienceDuty duty) c.claimedEffect person c.interval)
    (noVisit : NoVisitationAuthorityAfterPrescriptionByCanon199 c (.obedienceDuty duty) person)
    (noObey : NoObedienceAuthorityAfterPrescriptionByCanon199 c (.obedienceDuty duty) person) :
    ObedienceExclusionByCanon199 c duty := by
  refine ⟨person, affected, review, ?_⟩
  rw [reading]
  exact ⟨noVisit, noObey⟩
#print axioms worker1_c199n7_joint_obedience_both_consequences

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_joint_obedience_ongoing_visitor_prevents_joint
    (c : PrescriptionSubjectCase) duty
    (reading : c.visitationObedienceReading = .jointConsequences)
    (remains : forall p, Exists (fun authority =>
      c.visitationAuthorityAfterPrescription (.obedienceDuty duty) c.claimedEffect p authority c.interval)) :
    Not (ObedienceExclusionByCanon199 c duty) := by
  intro h
  obtain ⟨p, _, _, outcome⟩ := h
  rw [reading] at outcome
  obtain ⟨authority, stillVisited⟩ := remains p
  exact outcome.1 authority stillVisited
#print axioms worker1_c199n7_joint_obedience_ongoing_visitor_prevents_joint

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_corresponding_obedience_even_visitor_remains
    (c : PrescriptionSubjectCase) duty person authority
    (reading : c.visitationObedienceReading = .correspondingConsequence)
    (affected : c.faithfulAffectedByPrescription (.obedienceDuty duty) c.claimedEffect person c.interval)
    (review : c.ecclesiasticalAuthorityScopeReviewed (.obedienceDuty duty) c.claimedEffect person c.interval)
    (_remains : c.visitationAuthorityAfterPrescription (.obedienceDuty duty) c.claimedEffect person authority c.interval)
    (noObey : NoObedienceAuthorityAfterPrescriptionByCanon199 c (.obedienceDuty duty) person) :
    ObedienceExclusionByCanon199 c duty := by
  refine ⟨person, affected, review, ?_⟩
  rw [reading]
  exact noObey
#print axioms worker1_c199n7_corresponding_obedience_even_visitor_remains

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_corresponding_obedience_still_subject_no_total_loss
    (c : PrescriptionSubjectCase) duty
    (reading : c.visitationObedienceReading = .correspondingConsequence)
    (remains : forall p, Exists (fun authority =>
      c.obedienceAuthorityAfterPrescription (.obedienceDuty duty) c.claimedEffect p authority c.interval)) :
    Not (ObedienceExclusionByCanon199 c duty) := by
  intro h
  obtain ⟨p, _, _, outcome⟩ := h
  rw [reading] at outcome
  obtain ⟨authority, stillSubject⟩ := remains p
  exact outcome authority stillSubject
#print axioms worker1_c199n7_corresponding_obedience_still_subject_no_total_loss

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_unknown_visitation_authority_scope_no_exclusion
    (c : PrescriptionSubjectCase) right
    (unknown : forall p, Not (c.ecclesiasticalAuthorityScopeReviewed (.visitationRight right) c.claimedEffect p c.interval)) :
    Not (VisitationExclusionByCanon199 c right) := by
  intro h
  obtain ⟨p, _, review, _⟩ := h
  exact unknown p review
#print axioms worker1_c199n7_unknown_visitation_authority_scope_no_exclusion

open CanonLaw.Stage4.PrescriptionSubjects in
 theorem worker1_c199n7_other_effect_not_same_prescription_case
    (c : PrescriptionSubjectCase) effect (other : Not (c.claimedEffect = effect)) :
    Not (ReceivesCivilPrescriptionByCanon197 c effect) :=
  fun h => other h.2.2.2.2.1.1
#print axioms worker1_c199n7_other_effect_not_same_prescription_case


-- CIC:200:main@reconciled

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c200_unselected_known_express_rule_blocks_default
    (c : ComputationSourceCase) provision
    (_unselected : c.contraryCandidate = none)
    (express : ExpressContraryProvisionByCanon200 c provision) :
    Not (UsesDefaultComputation c) :=
  (express_contrary_provision_displaces_default_computation c provision express).2
#print axioms worker1_c200_unselected_known_express_rule_blocks_default

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c200_complete_survey_no_in_scope_exception
    (c : ComputationSourceCase)
    (survey : c.witnessSurveyComplete)
    (none : Not (HasExpressContraryByCanon200 c)) : UsesDefaultComputation c :=
  complete_survey_without_express_exception_uses_default c survey none
#print axioms worker1_c200_complete_survey_no_in_scope_exception

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c200_express_but_not_applicable_is_not_exception
    (c : ComputationSourceCase) provision
    (_express : c.expresslyChangesReckoning c.selectedLaw provision c.subject c.interval c.aspect)
    (inapplicable : Not (c.applicableContraryLaw c.selectedLaw provision c.subject c.interval c.aspect)) :
    Not (ExpressContraryProvisionByCanon200 c provision) := fun h => inapplicable h.1
#print axioms worker1_c200_express_but_not_applicable_is_not_exception

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c200_incomplete_survey_no_default
    (c : ComputationSourceCase) (unknown : Not c.witnessSurveyComplete) :
    Not (UsesDefaultComputation c) := unsurveyed_witness_does_not_establish_default c unknown
#print axioms worker1_c200_incomplete_survey_no_default

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c200_context_default_only_matching_scope
    (base : Context) (source : ComputationSourceCase)
    (sameSubject : source.subject = .rightAction base.rightHolder base.right base.action)
    (samePeriod : source.interval = base.interval) (sameAspect : source.aspect = base.source.aspect)
    (survey : source.witnessSurveyComplete)
    (none : Not (HasExpressContraryByCanon200 source)) :
    DefaultComputationAuthorizedFor
      (contextForCanon200 base source sameSubject samePeriod sameAspect (.default survey none))
      base.source.aspect :=
  ⟨sameAspect, surveyed_default_selects_canon201_to_203_rules base source sameSubject samePeriod sameAspect survey none⟩
#print axioms worker1_c200_context_default_only_matching_scope

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c200_context_express_rule_no_default
    (base : Context) (source : ComputationSourceCase)
    (sameSubject : source.subject = .rightAction base.rightHolder base.right base.action)
    (samePeriod : source.interval = base.interval) (sameAspect : source.aspect = base.source.aspect)
    provision (express : ExpressContraryProvisionByCanon200 source provision)
    (selected : source.selectedApplicableContraryRule provision source.subject source.interval source.aspect) :
    Not (DefaultComputationAuthorizedFor
      (contextForCanon200 base source sameSubject samePeriod sameAspect (.express provision express selected))
      base.source.aspect) := fun h =>
  express_exception_displaces_canon201_to_203_default base source sameSubject samePeriod sameAspect provision express selected h.2
#print axioms worker1_c200_context_express_rule_no_default

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c200_default_scope_does_not_license_other_aspect
    (c : Context) aspect (other : Not (c.source.aspect = aspect)) :
    Not (DefaultComputationAuthorizedFor c aspect) := fun h => other h.1
#print axioms worker1_c200_default_scope_does_not_license_other_aspect


-- CIC:201:p1@reconciled

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c201p1_continuous_uninterrupted_even_unaware_unable
    (c : Context) (f : ExerciseFacts) time
    (continuous : c.mode = .continuous)
    (authorized : DefaultComputationAuthorizedFor c .runningTime)
    (inside : withinPeriod c time)
    (_unaware : Not (f.aware c.rightHolder c.right c.action time))
    (_unable : Not (f.able c.rightHolder c.right c.action time)) :
    countsAt c f time := continuous_counts_every_interior_instant c f time continuous authorized inside
#print axioms worker1_c201p1_continuous_uninterrupted_even_unaware_unable

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c201p1_given_interval_start_and_finish_count
    (c : Context) (f : ExerciseFacts) (continuous : c.mode = .continuous)
    (authorized : DefaultComputationAuthorizedFor c .runningTime) :
    And (countsAt c f c.interval.start) (countsAt c f c.interval.finish) :=
  ⟨continuous_counts_every_interior_instant c f _ continuous authorized ⟨Nat.le_refl _, c.interval.ordered⟩,
    continuous_counts_every_interior_instant c f _ continuous authorized ⟨c.interval.ordered, Nat.le_refl _⟩⟩
#print axioms worker1_c201p1_given_interval_start_and_finish_count

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c201p1_express_contrary_no_default_count
    (c : Context) (f : ExerciseFacts) time (_continuous : c.mode = .continuous)
    (missing : Not (defaultRulesApply c)) :
    Not (countsAt c f time) := fun h => missing h.1.2
#print axioms worker1_c201p1_express_contrary_no_default_count

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c201p1_outside_interval_not_counted
    (c : Context) (f : ExerciseFacts) time
    (outside : Not (withinPeriod c time)) : Not (countsAt c f time) :=
  outside_period_never_counted c f time outside
#print axioms worker1_c201p1_outside_interval_not_counted


-- CIC:201:p2@reconciled

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c201p2_own_right_entitled_aware_able_counts
    (c : Context) (f : ExerciseFacts) time
    (useful : c.mode = .useful) (authorized : DefaultComputationAuthorizedFor c .runningTime)
    (inside : withinPeriod c time)
    (entitled : f.usefulTimeBelongsTo c.rightHolder c.right c.action c.interval)
    (own : f.holdsRight c.rightHolder c.right time)
    (aware : f.aware c.rightHolder c.right c.action time)
    (able : f.able c.rightHolder c.right c.action time) :
    countsAt c f time :=
  useful_able_and_aware_counts c f time useful authorized inside entitled own aware able
#print axioms worker1_c201p2_own_right_entitled_aware_able_counts

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c201p2_aware_able_but_no_own_right_not_counted
    (c : Context) (f : ExerciseFacts) time (useful : c.mode = .useful)
    (absent : Not (f.holdsRight c.rightHolder c.right time))
    (_aware : f.aware c.rightHolder c.right c.action time)
    (_able : f.able c.rightHolder c.right c.action time) :
    Not (countsAt c f time) := by
  intro h
  have active := h.2.2
  rw [runsAt, useful] at active
  exact absent active.2.1
#print axioms worker1_c201p2_aware_able_but_no_own_right_not_counted

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c201p2_no_entitlement_to_useful_time_not_counted
    (c : Context) (f : ExerciseFacts) time (useful : c.mode = .useful)
    (missing : Not (f.usefulTimeBelongsTo c.rightHolder c.right c.action c.interval)) :
    Not (countsAt c f time) := by
  intro h
  have active := h.2.2
  rw [runsAt, useful] at active
  exact missing active.1
#print axioms worker1_c201p2_no_entitlement_to_useful_time_not_counted

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c201p2_unaware_or_unable_either_blocks
    (c : Context) (f : ExerciseFacts) time (useful : c.mode = .useful)
    (either : Or (Not (f.aware c.rightHolder c.right c.action time))
      (Not (f.able c.rightHolder c.right c.action time))) :
    Not (countsAt c f time) := by
  cases either with
  | inl unaware => exact useful_unaware_instant_not_counted c f time useful unaware
  | inr unable => exact fun h => useful_blocked_by_inability c f time useful unable h.2.2
#print axioms worker1_c201p2_unaware_or_unable_either_blocks

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c201p2_different_action_awareness_not_same
    (c : Context) (f : ExerciseFacts) time action
    (_other : f.aware c.rightHolder c.right action time)
    (missing : Not (f.aware c.rightHolder c.right c.action time)) :
    Not (UsefulTimeRunsAt c f time) := fun h => missing h.2.2.1
#print axioms worker1_c201p2_different_action_awareness_not_same


-- CIC:202:p1@reconciled

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p1_default_midnight_and_24_hour_day
    (c : DayStartCase) (start : UsesDefaultComputation c.startSource)
    (duration : UsesDefaultComputation c.durationSource) :
    And (canon202LegalDay c ⟨c.midnight, 24⟩) (c.isMidnight c.midnight) :=
  default_day_starts_at_supplied_midnight c start duration
#print axioms worker1_c202p1_default_midnight_and_24_hour_day

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p1_express_alternate_start_default_duration
    (c : DayStartCase) provision instant
    (express : ExpressContraryProvisionByCanon200 c.startSource provision)
    (selected : c.startSource.selectedApplicableContraryRule provision c.startSource.subject c.startSource.interval c.startSource.aspect)
    (override : c.expressDifferentStart provision c.startSource.subject c.startSource.interval instant)
    (duration : UsesDefaultComputation c.durationSource) :
    canon202LegalDay c ⟨instant, 24⟩ :=
  ⟨express_day_start_overrides_midnight c provision instant express selected override, duration, rfl⟩
#print axioms worker1_c202p1_express_alternate_start_default_duration

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p1_day_without_default_duration_not_legal_default_day
    (c : DayStartCase) day (missing : Not (UsesDefaultComputation c.durationSource)) :
    Not (canon202LegalDay c day) := fun h => missing h.2.1
#print axioms worker1_c202p1_day_without_default_duration_not_legal_default_day

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p1_week_seven_days_with_default_scope
    (c : DurationReckoningCase) (week : c.unit = .week)
    (defaultRule : UsesDefaultComputation c.source) :
    FixedUnitDaysByCanon202 c 7 := .week week defaultRule
#print axioms worker1_c202p1_week_seven_days_with_default_scope

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p1_month_30_days_and_default_day_conversion
    (c : DurationReckoningCase) (month : c.unit = .month)
    (defaultRule : UsesDefaultComputation c.source)
    (ordinary : NoncalendarReckoningByCanon202 c)
    (dayDefault : UsesDefaultComputation c.daySource) :
    And (FixedUnitDaysByCanon202 c 30) (fixedHours c 720) :=
  ⟨.month month defaultRule ordinary, noncalendar_month_hours c month defaultRule ordinary dayDefault⟩
#print axioms worker1_c202p1_month_30_days_and_default_day_conversion

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p1_year_365_days_and_default_day_conversion
    (c : DurationReckoningCase) (year : c.unit = .year)
    (defaultRule : UsesDefaultComputation c.source)
    (ordinary : NoncalendarReckoningByCanon202 c)
    (dayDefault : UsesDefaultComputation c.daySource) :
    And (FixedUnitDaysByCanon202 c 365) (fixedHours c 8760) :=
  ⟨.year year defaultRule ordinary, useful_noncalendar_year_hours c year defaultRule ordinary dayDefault⟩
#print axioms worker1_c202p1_year_365_days_and_default_day_conversion

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p1_calendar_specified_no_fixed_month_or_year
    (c : DurationReckoningCase) (calendar : CalendarSpecifiedByCanon202 c) :
    And (Not (FixedUnitDaysByCanon202 c 30)) (Not (FixedUnitDaysByCanon202 c 365)) :=
  calendar_specification_displaces_fixed_month_and_year c calendar
#print axioms worker1_c202p1_calendar_specified_no_fixed_month_or_year

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p1_unknown_calendar_survey_no_ordinary_noncalendar
    (c : DurationReckoningCase) (unknown : Not c.calendarRuleSurveyComplete) :
    Not (NoncalendarReckoningByCanon202 c) := fun h => unknown h.2.1
#print axioms worker1_c202p1_unknown_calendar_survey_no_ordinary_noncalendar


-- CIC:202:p2@reconciled

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p2_continuous_month_calendar_without_designation
    (c : DurationReckoningCase) (defaultRule : UsesDefaultComputation c.source)
    (continuous : c.mode = .continuous) (month : c.unit = .month)
    (_noDesignation : Not (CalendarSpecifiedByCanon202 c)) :
    CalendarReckoningRequiredByCanon202p2 c := ⟨defaultRule, continuous, Or.inl month⟩
#print axioms worker1_c202p2_continuous_month_calendar_without_designation

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p2_continuous_year_calendar_without_designation
    (c : DurationReckoningCase) (defaultRule : UsesDefaultComputation c.source)
    (continuous : c.mode = .continuous) (year : c.unit = .year)
    (_noDesignation : Not (CalendarSpecifiedByCanon202 c)) :
    CalendarReckoningRequiredByCanon202p2 c := ⟨defaultRule, continuous, Or.inr year⟩
#print axioms worker1_c202p2_continuous_year_calendar_without_designation

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p2_continuous_calendar_no_any_fixed_hours
    (c : DurationReckoningCase) hours (calendar : CalendarReckoningRequiredByCanon202p2 c) :
    Not (fixedHours c hours) := continuous_calendar_reckoning_defeats_fixed_hours c hours calendar
#print axioms worker1_c202p2_continuous_calendar_no_any_fixed_hours

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p2_continuous_week_not_calendar_month_or_year
    (c : DurationReckoningCase) (week : c.unit = .week) :
    Not (CalendarReckoningRequiredByCanon202p2 c) := by
  intro h
  rcases h.2.2 with month | year
  · cases week.symm.trans month
  · cases week.symm.trans year
#print axioms worker1_c202p2_continuous_week_not_calendar_month_or_year

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c202p2_no_default_rule_no_local_calendar_requirement
    (c : DurationReckoningCase) (missing : Not (UsesDefaultComputation c.source)) :
    Not (CalendarReckoningRequiredByCanon202p2 c) := fun h => missing h.1
#print axioms worker1_c202p2_no_default_rule_no_local_calendar_requirement


-- CIC:203:p1@reconciled

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p1_actual_period_at_legal_day_start_counted
    (c : InitialDayCase) (defaultRule : UsesDefaultComputation c.source)
    (start : c.source.interval.start = c.dayStart) :
    countInitialDay c (.default defaultRule) = true :=
  initial_day_exception c defaultRule start
#print axioms worker1_c203p1_actual_period_at_legal_day_start_counted

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p1_later_start_default_not_counted
    (c : InitialDayCase) (defaultRule : UsesDefaultComputation c.source)
    (later : c.dayStart.tick < c.source.interval.start.tick) :
    countInitialDay c (.default defaultRule) = false := by
  apply initial_day_excluded_by_default c defaultRule
  intro same
  rw [same] at later
  exact Nat.lt_irrefl _ later
#print axioms worker1_c203p1_later_start_default_not_counted

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p1_express_inclusion_later_day
    (c : InitialDayCase) provision
    (_later : c.dayStart.tick < c.source.interval.start.tick)
    (express : ExpressContraryProvisionByCanon200 c.source provision)
    (selected : c.source.selectedApplicableContraryRule provision c.source.subject c.source.interval c.source.aspect)
    (specified : c.expressInitialInclusion provision c.source.subject c.source.interval true) :
    countInitialDay c (.express provision true express selected specified) = true := rfl
#print axioms worker1_c203p1_express_inclusion_later_day

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p1_express_exclusion_even_beginning_of_day
    (c : InitialDayCase) provision
    (_atBeginning : c.source.interval.start = c.dayStart)
    (express : ExpressContraryProvisionByCanon200 c.source provision)
    (selected : c.source.selectedApplicableContraryRule provision c.source.subject c.source.interval c.source.aspect)
    (specified : c.expressInitialInclusion provision c.source.subject c.source.interval false) :
    countInitialDay c (.express provision false express selected specified) = false := rfl
#print axioms worker1_c203p1_express_exclusion_even_beginning_of_day

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p1_raw_distinct_endpoint_count_increment (n : Nat) :
    countedCalendarDays n false true true = countedCalendarDays n false false true + 1 := by
  simp [countedCalendarDays, Nat.add_assoc]
#print axioms worker1_c203p1_raw_distinct_endpoint_count_increment

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p1_raw_same_date_at_most_once (initial final : Bool) :
    countedCalendarDays 0 true initial final <= 1 :=
  same_date_not_double_counted initial final
#print axioms worker1_c203p1_raw_same_date_at_most_once


-- CIC:203:p2@reconciled

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_default_final_day_included
    (c : FinalDayCase) (defaultRule : UsesDefaultComputation c.source) :
    countFinalDay c (.default defaultRule) = true :=
  final_day_included_by_default c defaultRule
#print axioms worker1_c203p2_default_final_day_included

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_express_rule_can_include_or_exclude_final
    (c : FinalDayCase) provision includeDay
    (express : ExpressContraryProvisionByCanon200 c.source provision)
    (selected : c.source.selectedApplicableContraryRule provision c.source.subject c.source.interval c.source.aspect)
    (specified : c.expressFinalInclusion provision c.source.subject c.source.interval c.finalDate includeDay) :
    countFinalDay c (.express provision includeDay express selected specified) = includeDay :=
  final_day_contrary_rule c provision includeDay express selected specified
#print axioms worker1_c203p2_express_rule_can_include_or_exclude_final

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_triggering_anchor_conditional
    (c : CalendarEndpointCase) (reading : c.reading = .triggeringDate)
    (monthOrYear : CalendarMonthOrYear c.period) :
    CalendarAnchorDateByCanon203p2 c = c.triggerDate := by
  cases period : c.period with
  | weeks n => rw [period] at monthOrYear; exact False.elim monthOrYear
  | months n => simp [CalendarAnchorDateByCanon203p2, reading, period]
  | years n => simp [CalendarAnchorDateByCanon203p2, reading, period]
#print axioms worker1_c203p2_triggering_anchor_conditional

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_first_counted_anchor_conditional
    (c : CalendarEndpointCase) (reading : c.reading = .firstCountedDate) :
    CalendarAnchorDateByCanon203p2 c = c.firstCountedDate := by
  cases period : c.period <;> simp [CalendarAnchorDateByCanon203p2, reading, period]
#print axioms worker1_c203p2_first_counted_anchor_conditional

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_excluded_trigger_means_distinct_anchor_dates
    (c : CalendarEndpointCase) (excluded : countInitialDay c.initial c.initialDecision = false) :
    Not (c.firstCountedDate = c.triggerDate) := by
  intro same
  have differentOrdinal := c.firstCountedDateRule
  rw [excluded, same] at differentOrdinal
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) differentOrdinal
#print axioms worker1_c203p2_excluded_trigger_means_distinct_anchor_dates

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_counted_trigger_means_same_anchor_dates
    (c : CalendarEndpointCase) (counted : countInitialDay c.initial c.initialDecision = true) :
    c.firstCountedDate = c.triggerDate := by
  apply c.calendar.ordinalDayInjective _ _ c.validFirstCounted c.validTrigger
  have sameOrdinal := c.firstCountedDateRule
  simp [counted] at sameOrdinal
  exact sameOrdinal
#print axioms worker1_c203p2_counted_trigger_means_same_anchor_dates

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_valid_calendar_endpoint_under_applicable_rules
    (c : CalendarEndpointCase) (defaultRule : UsesDefaultComputation c.source)
    (authorized : CalendarPeriodAuthorizedByCanon203p2 c)
    (monthOrYear : CalendarMonthOrYear c.period)
    (valid : c.calendar.validDate (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date) :
    Canon203p2FinalDay c (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period) :=
  .byCalendar defaultRule authorized monthOrYear valid
#print axioms worker1_c203p2_valid_calendar_endpoint_under_applicable_rules

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_missing_corresponding_day_month_end
    (c : CalendarEndpointCase) n (months : c.period = .months n)
    (missing : c.calendar.model.lastDay (c.calendar.model.monthsLater (CalendarAnchorDateByCanon203p2 c) n).1
      (c.calendar.model.monthsLater (CalendarAnchorDateByCanon203p2 c) n).2 < (CalendarAnchorDateByCanon203p2 c).day) :
    (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date.day =
      c.calendar.model.lastDay (c.calendar.model.monthsLater (CalendarAnchorDateByCanon203p2 c) n).1
        (c.calendar.model.monthsLater (CalendarAnchorDateByCanon203p2 c) n).2 := by
  rw [months]
  exact month_endpoint_missing_day c.calendar.model (CalendarAnchorDateByCanon203p2 c) n missing
#print axioms worker1_c203p2_missing_corresponding_day_month_end

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_paused_useful_span_no_direct_calendar_route
    (c : CalendarEndpointCase) (endpoint : FinalEndpoint)
    (useful : c.duration.mode = .useful) (interrupted : Not c.usefulCalendarSpanUninterrupted) :
    Not (Canon203p2FinalDay c endpoint) := by
  intro h
  cases h with
  | byCalendar _ authorization _ _ =>
      rcases authorization.2.1 with continuous | uninterrupted
      · cases useful.symm.trans continuous
      · exact interrupted uninterrupted
  | byWeek _ _ _ _ authorization _ _ =>
      rcases authorization.2.1 with continuous | uninterrupted
      · cases useful.symm.trans continuous
      · exact interrupted uninterrupted
#print axioms worker1_c203p2_paused_useful_span_no_direct_calendar_route

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_invalid_calendar_endpoint_not_legal
    (c : CalendarEndpointCase) endpoint
    (monthOrYear : CalendarMonthOrYear c.period)
    (invalid : Not (c.calendar.validDate (defaultFinalEndpoint c.calendar.model (CalendarAnchorDateByCanon203p2 c) c.period).date)) :
    Not (Canon203p2FinalDay c endpoint) := by
  intro h
  cases h with
  | byCalendar _ _ _ valid => exact invalid valid
  | byWeek n _ weeks _ _ _ _ =>
      rw [weeks] at monthOrYear
      exact False.elim monthOrYear
#print axioms worker1_c203p2_invalid_calendar_endpoint_not_legal

open CanonLaw.Stage4.TimeComputation in
 theorem worker1_c203p2_actual_express_endpoint_rejects_default
    (c : CalendarEndpointCase) other endpoint provision
    (express : ExpressFinalEndpointByCanon203p2 c provision other) :
    Not (Canon203p2FinalDay c endpoint) :=
  contrary_endpoint_has_no_default_canon203p2_route c other endpoint provision express
#print axioms worker1_c203p2_actual_express_endpoint_rejects_default


-- CIC:204:p1@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c204p1_baptismal_faithful_source_call
    (c : MissionOfFaithful) : FaithfulMissionByCanon204 c :=
  baptismal_faithful_have_source_mission_call c
#print axioms worker1_c204p1_baptismal_faithful_source_call

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c204p1_communion_not_precondition_for_source_faithful
    (c : MissionOfFaithful)
    (_notFull : Not (c.baptismalPerson.inCommunion c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.assessedAt)) :
    ChristianFaithfulByCanon204 c.baptismalPerson :=
  (baptismal_faithful_have_source_mission_call c).1
#print axioms worker1_c204p1_communion_not_precondition_for_source_faithful

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c204p1_mission_call_independent_of_actual_exercise
    (c : MissionOfFaithful)
    (none : forall event, Not (c.missionExerciseFor event c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.condition)) :
    And (CalledToChurchMissionByCanon204 c) (Not (ActualMissionExerciseByCanon204 c)) := by
  refine ⟨(baptismal_faithful_have_source_mission_call c).2.2.2.2, ?_⟩
  intro h
  obtain ⟨event, _, _, _, _, exercise⟩ := h.2
  exact none event exercise
#print axioms worker1_c204p1_mission_call_independent_of_actual_exercise

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c204p1_all_three_source_participations
    (c : MissionOfFaithful) :
    And (FaithfulParticipationByCanon204 c .priestly)
      (And (FaithfulParticipationByCanon204 c .prophetic) (FaithfulParticipationByCanon204 c .royal)) := by
  have h := baptismal_faithful_have_source_mission_call c
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
#print axioms worker1_c204p1_all_three_source_participations


-- CIC:204:p2@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c204p2_same_church_and_successor_governance
    (c : VisibleChurchGovernance)
    (christ : c.isChurchOfChrist c.churchOfChrist)
    (catholic : c.isCatholicChurch c.catholicChurch)
    (society : c.constitutedAndOrderedInWorld c.churchOfChrist c.assessedAt)
    (subsists : c.subsistsIn c.churchOfChrist c.catholicChurch)
    (successor : c.successorOfPeterAt c.successor c.assessedAt)
    (governed : c.governedBySuccessorAt c.catholicChurch c.successor c.assessedAt)
    (bishops : c.governedByBishopsInCommunionWith c.catholicChurch c.successor c.assessedAt) :
    GovernanceDescriptionByCanon204 c := ⟨christ, catholic, society, subsists, successor, governed, bishops⟩
#print axioms worker1_c204p2_same_church_and_successor_governance

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c204p2_missing_successor_governance_blocks_description
    (c : VisibleChurchGovernance)
    (absent : Not (c.governedBySuccessorAt c.catholicChurch c.successor c.assessedAt)) :
    Not (GovernanceDescriptionByCanon204 c) :=
  fun h => absent (canon204_governance_description_requires_both_authority_components c h).1
#print axioms worker1_c204p2_missing_successor_governance_blocks_description

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c204p2_unrelated_successor_communion_not_same_governance
    (c : VisibleChurchGovernance) other
    (_other : c.governedByBishopsInCommunionWith c.catholicChurch other c.assessedAt)
    (absent : Not (c.governedByBishopsInCommunionWith c.catholicChurch c.successor c.assessedAt)) :
    Not (GovernanceDescriptionByCanon204 c) :=
  fun h => absent (canon204_governance_description_requires_both_authority_components c h).2
#print axioms worker1_c204p2_unrelated_successor_communion_not_same_governance

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c204p2_subsistence_distinct_relation_not_identity
    (c : VisibleChurchGovernance) (h : GovernanceDescriptionByCanon204 c) :
    c.subsistsIn c.churchOfChrist c.catholicChurch := h.2.2.2.1
#print axioms worker1_c204p2_subsistence_distinct_relation_not_identity


-- CIC:205:main@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c205_same_person_church_time_three_bonds
    (c : FullCommunionCase)
    (faithful : ChristianFaithfulByCanon204 c.baptismalPerson)
    (church : c.isCatholicChurch c.catholicChurch)
    (visible : c.visibleUnionWithChrist c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt)
    (profession : c.professionOfFaithBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt)
    (sacramental : c.sacramentalBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt)
    (governance : c.ecclesiasticalGovernanceBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt) :
    FullyInCommunionByCanon205 c := ⟨faithful, church, visible, profession, sacramental, governance⟩
#print axioms worker1_c205_same_person_church_time_three_bonds

open CanonLaw.Stage4.PeopleOfGod CanonLaw.Stage4.BaptismalPersonhood in
 theorem worker1_c205_baptismal_faithful_no_profession_not_full
    (c : FullCommunionCase)
    (missing : Not (c.professionOfFaithBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt)) :
    And (ChristianFaithfulByCanon204 c.baptismalPerson) (Not (FullyInCommunionByCanon205 c)) :=
  ⟨coherent_baptism_constitutes_person c.baptismalPerson,
    baptism_without_visible_bonds_does_not_establish_full_communion c missing⟩
#print axioms worker1_c205_baptismal_faithful_no_profession_not_full

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c205_other_church_sacramental_bond_insufficient
    (c : FullCommunionCase) otherChurch
    (_other : c.sacramentalBond c.baptismalPerson.person otherChurch c.baptismalPerson.assessedAt)
    (missing : Not (c.sacramentalBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt)) :
    Not (FullyInCommunionByCanon205 c) :=
  fun h => missing (canon205_full_communion_requires_all_three_visible_bonds c h).2.1
#print axioms worker1_c205_other_church_sacramental_bond_insufficient

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c205_no_governance_bond_no_full_communion
    (c : FullCommunionCase)
    (missing : Not (c.ecclesiasticalGovernanceBond c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt)) :
    Not (FullyInCommunionByCanon205 c) :=
  fun h => missing (canon205_full_communion_requires_all_three_visible_bonds c h).2.2
#print axioms worker1_c205_no_governance_bond_no_full_communion

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c205_no_visible_union_no_full_communion
    (c : FullCommunionCase)
    (missing : Not (c.visibleUnionWithChrist c.baptismalPerson.person c.catholicChurch c.baptismalPerson.assessedAt)) :
    Not (FullyInCommunionByCanon205 c) := fun h => missing h.2.2.1
#print axioms worker1_c205_no_visible_union_no_full_communion


-- CIC:206:p1@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p1_actual_recognized_desire_special_union
    (c : CatechumenCase) event time
    (church : c.isChurchOfChrist c.church)
    (recognized : c.recognizedCatechumenAt c.person c.church c.assessedAt)
    (actual : c.facts.facts.eventOccurred event time) (before : time.tick <= c.assessedAt.tick)
    (desire : c.explicitDesireForIncorporation event c.person c.church)
    (moved : c.desireUnderHolySpirit event c.person) :
    CatechumenUnionByCanon206p1 c := ⟨church, recognized, event, time, actual, before, desire, moved⟩
#print axioms worker1_c206p1_actual_recognized_desire_special_union

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p1_relation_before_baptism
    (c : CatechumenCase) (desire : CatechumenDesireByCanon206p1 c)
    (unbaptized : Not (c.facts.facts.hasStatus c.person .baptized c.assessedAt)) :
    And (CatechumenUnionByCanon206p1 c) (Not (c.facts.facts.hasStatus c.person .baptized c.assessedAt)) :=
  catechumenal_relation_can_precede_baptism c desire unbaptized
#print axioms worker1_c206p1_relation_before_baptism

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p1_desire_union_without_life_evidence
    (c : CatechumenCase) (desire : CatechumenDesireByCanon206p1 c)
    (unproved : Not (c.livesFaith c.person c.assessedAt)) :
    And (ChurchCherishesCatechumenByCanon206p1 c) (Not (CatechumenLifeBondByCanon206p1 c)) :=
  ⟨desire, fun h => unproved h.2.1⟩
#print axioms worker1_c206p1_desire_union_without_life_evidence

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p1_no_explicit_desire_for_identified_church
    (c : CatechumenCase)
    (missing : forall e, Not (c.explicitDesireForIncorporation e c.person c.church)) :
    Not (CatechumenUnionByCanon206p1 c) := by
  intro h
  obtain ⟨event, _, _, _, desire, _⟩ := h.2.2
  exact missing event desire
#print axioms worker1_c206p1_no_explicit_desire_for_identified_church

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p1_life_bond_same_person
    (c : CatechumenCase) (union : CatechumenUnionByCanon206p1 c)
    (faith : c.livesFaith c.person c.assessedAt) (hope : c.livesHope c.person c.assessedAt)
    (charity : c.livesCharity c.person c.assessedAt) : CatechumenLifeBondByCanon206p1 c :=
  ⟨union, faith, hope, charity⟩
#print axioms worker1_c206p1_life_bond_same_person


-- CIC:206:p2@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p2_care_due_without_actual_invitation
    (c : CatechumenCase) (union : CatechumenUnionByCanon206p1 c)
    (none : Not (ActualGospelInvitationByCanon206p2 c)) :
    And (CatechumenCareByCanon206p2 c) (Not (CatechumenCareFulfilledByCanon206p2 c)) :=
  ⟨union, fun h => none h.2.1⟩
#print axioms worker1_c206p2_care_due_without_actual_invitation

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p2_specific_prerogative_available
    (c : CatechumenCase) privilege law (care : CatechumenCareByCanon206p2 c)
    (proper : c.prerogativeProperToChristians privilege)
    (applicable : c.applicableCatechumenPrerogative law privilege c.church c.person c.assessedAt)
    (recognized : c.prerogativeRecognized law privilege c.church c.person c.assessedAt) :
    CatechumenPrerogativeByCanon206p2 c privilege := ⟨care, proper, law, applicable, recognized⟩
#print axioms worker1_c206p2_specific_prerogative_available

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p2_generic_christian_prerogative_without_catechumen_norm
    (c : CatechumenCase) privilege
    (_proper : c.prerogativeProperToChristians privilege)
    (missing : forall law, Not (c.applicableCatechumenPrerogative law privilege c.church c.person c.assessedAt)) :
    Not (CatechumenPrerogativeByCanon206p2 c privilege) := by
  intro h
  obtain ⟨law, applicable, _⟩ := h.2.2
  exact missing law applicable
#print axioms worker1_c206p2_generic_christian_prerogative_without_catechumen_norm

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p2_missing_same_catechumen_grant_prevents_fulfillment
    (c : CatechumenCase) law privilege
    (applicable : c.applicableCatechumenPrerogative law privilege c.church c.person c.assessedAt)
    (missing : Not (c.prerogativeRecognized law privilege c.church c.person c.assessedAt)) :
    Not (CatechumenCareFulfilledByCanon206p2 c) := fun h => missing (h.2.2.2.2 law privilege applicable).2
#print axioms worker1_c206p2_missing_same_catechumen_grant_prevents_fulfillment

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c206p2_complete_actual_care
    (c : CatechumenCase) (care : CatechumenCareByCanon206p2 c)
    (invite : ActualGospelInvitationByCanon206p2 c)
    (introduced : ActualRitesIntroductionByCanon206p2 c)
    (survey : c.prerogativeSurveyComplete)
    (grants : forall law privilege, c.applicableCatechumenPrerogative law privilege c.church c.person c.assessedAt ->
      And (c.prerogativeProperToChristians privilege) (c.prerogativeRecognized law privilege c.church c.person c.assessedAt)) :
    CatechumenCareFulfilledByCanon206p2 c := ⟨care, invite, introduced, survey, grants⟩
#print axioms worker1_c206p2_complete_actual_care


-- CIC:207:p1@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c207p1_recognized_minister_is_cleric (c : EcclesialRoleCase)
    (minister : c.sacredMinisterInLaw c.baptismalPerson.person c.baptismalPerson.assessedAt) :
    ClericalClassificationByCanon207p1 c :=
  sacred_minister_is_cleric_in_canonical_classification c minister
#print axioms worker1_c207p1_recognized_minister_is_cleric

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c207p1_reviewed_nonminister_is_lay (c : EcclesialRoleCase)
    (review : c.ministerialStatusReviewComplete)
    (nonminister : Not (c.sacredMinisterInLaw c.baptismalPerson.person c.baptismalPerson.assessedAt)) :
    LayClassificationByCanon207p1 c :=
  nonminister_is_lay_in_canonical_classification c review nonminister
#print axioms worker1_c207p1_reviewed_nonminister_is_lay

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c207p1_unknown_status_not_lay (c : EcclesialRoleCase)
    (missing : Not c.ministerialStatusReviewComplete) : Not (LayClassificationByCanon207p1 c) :=
  fun h => missing h.2.1
#print axioms worker1_c207p1_unknown_status_not_lay

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c207p1_cannot_both (c : EcclesialRoleCase)
    (cleric : ClericalClassificationByCanon207p1 c) : Not (LayClassificationByCanon207p1 c) :=
  clerical_and_lay_classifications_exclusive c cleric
#print axioms worker1_c207p1_cannot_both


-- CIC:207:p2@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c207p2_recognized_profession_either_role
    (c : ConsecratedStateCase) (role : FaithfulRoleByCanon207 c)
    (actual : c.role.baptismalPerson.facts.facts.eventOccurred c.professionEvent c.professionAt)
    (order : c.professionAt.tick <= c.role.baptismalPerson.assessedAt.tick)
    (professed : c.professionOfCounselsThrough c.professionEvent c.role.baptismalPerson.person c.bond)
    (recognized : c.recognizedAndSanctionedBond c.professionEvent c.role.baptismalPerson.church c.bond c.professionAt)
    (continuing : c.consecrationContinuing c.role.baptismalPerson.person c.professionEvent c.role.baptismalPerson.assessedAt) :
    ConsecratedFaithfulByCanon207p2 c :=
  And.intro role (And.intro actual (And.intro order (And.intro professed (And.intro recognized continuing))))
#print axioms worker1_c207p2_recognized_profession_either_role

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c207p2_unrecognized_bond_excluded
    (c : ConsecratedStateCase)
    (missing : Not (c.recognizedAndSanctionedBond c.professionEvent c.role.baptismalPerson.church c.bond c.professionAt)) :
    Not (ConsecratedFaithfulByCanon207p2 c) := fun h => missing h.2.2.2.2.1
#print axioms worker1_c207p2_unrecognized_bond_excluded

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c207p2_cleric_retains_source_state_description
    (c : ConsecratedStateCase) (cleric : c.faithfulState = .cleric)
    (consecrated : ConsecratedFaithfulByCanon207p2 c) :
    And (ClericalClassificationByCanon207p1 c.role)
      (And (ConsecratedStateOutsideHierarchyByCanon207p2 c)
        (ConsecratedStateBelongsToLifeAndHolinessByCanon207p2 c)) := by
  have role := consecrated.1
  rw [FaithfulRoleByCanon207, cleric] at role
  exact And.intro role (consecrated_state_is_not_itself_hierarchical_membership c consecrated)
#print axioms worker1_c207p2_cleric_retains_source_state_description


-- CIC:208:main@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c208_distinct_functions_equal_dignity
    (c : FaithfulEqualityCase) (church : c.first.church = c.second.church)
    (time : c.first.assessedAt = c.second.assessedAt)
    (distinct : Not (c.firstFunction = c.secondFunction)) :
    And (EqualityByCanon208 c) (Not (c.firstFunction = c.secondFunction)) :=
  equality_of_dignity_can_coexist_with_distinct_functions c church time distinct
#print axioms worker1_c208_distinct_functions_equal_dignity

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c208_missing_cooperation_preserves_equality
    (c : FaithfulEqualityCase) (equality : EqualityByCanon208 c)
    (missing : Not (c.cooperatesInBodyBuilding c.second.person c.second.church c.second.condition c.secondFunction c.second.assessedAt)) :
    And (EqualityByCanon208 c) (Not (ActualCooperationByCanon208 c)) :=
  And.intro equality (fun h => missing h.2.2.2.2)
#print axioms worker1_c208_missing_cooperation_preserves_equality

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c208_both_cooperate_according_to_own_function
    (c : FaithfulEqualityCase) (equality : EqualityByCanon208 c)
    (firstFunction : c.holdsFunctionAt c.first.person c.first.church c.firstFunction c.first.assessedAt)
    (secondFunction : c.holdsFunctionAt c.second.person c.second.church c.secondFunction c.second.assessedAt)
    (first : c.cooperatesInBodyBuilding c.first.person c.first.church c.first.condition c.firstFunction c.first.assessedAt)
    (second : c.cooperatesInBodyBuilding c.second.person c.second.church c.second.condition c.secondFunction c.second.assessedAt) :
    ActualCooperationByCanon208 c :=
  And.intro equality (And.intro firstFunction (And.intro secondFunction (And.intro first second)))
#print axioms worker1_c208_both_cooperate_according_to_own_function


-- CIC:209:p1@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c209p1_duty_of_faithful (c : UniversalAndParticularDuties) :
    CommunionDutyByCanon209p1 c := faithful_must_maintain_communion c
#print axioms worker1_c209p1_duty_of_faithful

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c209p1_noncompliant_conduct_retains_duty
    (c : UniversalAndParticularDuties)
    (missing : Not (c.conductMaintainsCommunionAt c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.assessedAt)) :
    And (CommunionDutyByCanon209p1 c) (Not (CommunionDutyFulfilledByCanon209p1 c)) :=
  And.intro (faithful_must_maintain_communion c) (fun h => missing h.2.2)
#print axioms worker1_c209p1_noncompliant_conduct_retains_duty

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c209p1_actual_maintenance_and_conduct
    (c : UniversalAndParticularDuties)
    (maintenance : c.maintainsCommunionAt c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.assessedAt)
    (conduct : c.conductMaintainsCommunionAt c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.assessedAt) :
    CommunionDutyFulfilledByCanon209p1 c :=
  And.intro (faithful_must_maintain_communion c) (And.intro maintenance conduct)
#print axioms worker1_c209p1_actual_maintenance_and_conduct


-- CIC:209:p2@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c209p2_universal_owed_duty_without_diligence
    (c : UniversalAndParticularDuties) duty
    (universal : c.isUniversalChurch c.universalChurch)
    (owed : c.dutyOwed c.baptismalPerson.person c.universalChurch duty c.baptismalPerson.assessedAt)
    (missing : Not (c.fulfillsWithGreatDiligence c.baptismalPerson.person c.universalChurch duty c.baptismalPerson.assessedAt)) :
    And (UniversalChurchDutyByCanon209p2 c duty) (Not (UniversalDutyFulfilledByCanon209p2 c duty)) :=
  And.intro (faithful_owes_diligent_duties_to_universal_church c duty universal owed) (fun h => missing h.2)
#print axioms worker1_c209p2_universal_owed_duty_without_diligence

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c209p2_particular_duty_requires_legal_belonging
    (c : UniversalAndParticularDuties) duty
    (missing : forall law, Not (c.belongsAccordingToLaw law c.baptismalPerson.person c.particularChurch c.baptismalPerson.assessedAt)) :
    Not (ParticularChurchDutyByCanon209p2 c duty) := by
  intro h
  obtain ⟨law, belongs⟩ := particular_church_duties_depend_on_juridic_belonging c duty h
  exact missing law belongs
#print axioms worker1_c209p2_particular_duty_requires_legal_belonging

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c209p2_particular_same_duty_fulfilled
    (c : UniversalAndParticularDuties) duty law
    (particular : c.isParticularChurch c.particularChurch)
    (belongs : c.belongsAccordingToLaw law c.baptismalPerson.person c.particularChurch c.baptismalPerson.assessedAt)
    (owed : c.dutyOwed c.baptismalPerson.person c.particularChurch duty c.baptismalPerson.assessedAt)
    (actual : c.fulfillsWithGreatDiligence c.baptismalPerson.person c.particularChurch duty c.baptismalPerson.assessedAt) :
    ParticularDutyFulfilledByCanon209p2 c duty :=
  And.intro (particular_duty_is_conditioned_on_lawful_belonging c duty law particular belongs owed) actual
#print axioms worker1_c209p2_particular_same_duty_fulfilled


-- CIC:210:main@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c210_own_condition_duty (c : GrowthAndHolinessDuty) :
    GrowthDutyByCanon210 c := canon210_duties_are_condition_sensitive c
#print axioms worker1_c210_own_condition_duty

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c210_missing_sanctification_effort_retains_duty
    (c : GrowthAndHolinessDuty)
    (missing : Not (c.directsEffortsToward c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.condition .continualSanctification c.baptismalPerson.assessedAt)) :
    And (GrowthDutyByCanon210 c) (Not (GrowthDutyFulfilledByCanon210 c)) :=
  And.intro (canon210_duties_are_condition_sensitive c) (fun h => missing (h.2 .continualSanctification))
#print axioms worker1_c210_missing_sanctification_effort_retains_duty

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c210_effort_toward_all_three
    (c : GrowthAndHolinessDuty)
    (holy : c.directsEffortsToward c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.condition .holyLife c.baptismalPerson.assessedAt)
    (growth : c.directsEffortsToward c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.condition .growthOfChurch c.baptismalPerson.assessedAt)
    (sanctity : c.directsEffortsToward c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.condition .continualSanctification c.baptismalPerson.assessedAt) :
    GrowthDutyFulfilledByCanon210 c := by
  refine And.intro (canon210_duties_are_condition_sensitive c) ?_
  intro aim
  cases aim
  exact holy
  exact growth
  exact sanctity
#print axioms worker1_c210_effort_toward_all_three


-- CIC:211:main@archive-be259afe3e25

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c211_right_and_duty_attach (c : EvangelizationRightAndDuty) :
    And (EvangelizationDutyByCanon211 c) (EvangelizationRightByCanon211 c) :=
  canon211_work_is_both_right_and_duty c
#print axioms worker1_c211_right_and_duty_attach

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c211_no_work_still_right_and_duty
    (c : EvangelizationRightAndDuty) (missing : Not (ActualEvangelizationWorkByCanon211 c)) :
    And (EvangelizationByCanon211 c) (Not (ActualEvangelizationWorkByCanon211 c)) :=
  And.intro (canon211_work_is_both_right_and_duty c) missing
#print axioms worker1_c211_no_work_still_right_and_duty

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c211_actual_same_faithful_work
    (c : EvangelizationRightAndDuty) event time
    (actual : c.baptismalPerson.facts.facts.eventOccurred event time)
    (afterBaptism : c.baptismalPerson.baptism.occurredAt.tick <= time.tick)
    (beforeAssessment : time.tick <= c.baptismalPerson.assessedAt.tick)
    (work : c.worksForIncreasingReachOfDivineSalvationMessage event c.baptismalPerson.person c.baptismalPerson.church) :
    ActualEvangelizationWorkByCanon211 c :=
  ⟨event, time, actual, afterBaptism, beforeAssessment, work⟩
#print axioms worker1_c211_actual_same_faithful_work

open CanonLaw.Stage4.PeopleOfGod in
 theorem worker1_c211_future_only_event_not_actual_work
    (c : EvangelizationRightAndDuty)
    (future : forall event time,
      c.baptismalPerson.facts.facts.eventOccurred event time -> c.worksForIncreasingReachOfDivineSalvationMessage event c.baptismalPerson.person c.baptismalPerson.church ->
      c.baptismalPerson.assessedAt.tick < time.tick) :
    Not (ActualEvangelizationWorkByCanon211 c) := by
  intro h
  obtain ⟨event, time, actual, _, before, work⟩ := h
  exact Nat.not_lt_of_ge before (future event time actual work)
#print axioms worker1_c211_future_only_event_not_actual_work


-- CIC:212:p1@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p1_teacher_or_ruler_applicable
    (c : PastoralResponseCase)
    (actual : c.baptismalPerson.facts.facts.eventOccurred c.pastoralAct c.pastoralActAt)
    (before : c.pastoralActAt.tick <= c.baptismalPerson.assessedAt.tick)
    (pastor : c.sacredPastorRepresentsChristAt c.pastor c.baptismalPerson.church c.pastoralActAt)
    (route : Or (c.declaresAsFaithTeacher c.pastoralAct c.pastor c.baptismalPerson.church)
      (c.establishesAsChurchRuler c.pastoralAct c.pastor c.baptismalPerson.church))
    (scope : c.concernsFaithful c.pastoralAct c.baptismalPerson.person c.baptismalPerson.assessedAt) :
    PastoralObedienceByCanon212p1 c :=
  ⟨CanonLaw.Stage4.BaptismalPersonhood.coherent_baptism_constitutes_person c.baptismalPerson, actual, before, pastor, route, scope⟩
#print axioms worker1_c212p1_teacher_or_ruler_applicable

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p1_private_statement_no_source_duty
    (c : PastoralResponseCase)
    (noTeaching : Not (c.declaresAsFaithTeacher c.pastoralAct c.pastor c.baptismalPerson.church))
    (noRuling : Not (c.establishesAsChurchRuler c.pastoralAct c.pastor c.baptismalPerson.church)) :
    Not (PastoralObedienceByCanon212p1 c) := by
  intro h
  cases pastoral_obedience_is_limited_to_qualified_pastoral_acts c h with
  | inl member => exact noTeaching member
  | inr member => exact noRuling member
#print axioms worker1_c212p1_private_statement_no_source_duty

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p1_duty_without_obedience
    (c : PastoralResponseCase) (due : PastoralObedienceByCanon212p1 c)
    (missing : Not (c.christianObedienceWithOwnResponsibility c.pastoralAct c.baptismalPerson.person c.baptismalPerson.assessedAt)) :
    And (PastoralObedienceByCanon212p1 c) (Not (PastoralObedienceFulfilledByCanon212p1 c)) :=
  And.intro due (fun h => missing h.2)
#print axioms worker1_c212p1_duty_without_obedience


-- CIC:212:p2@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p2_permission_without_communication
    (c : PastoralResponseCase)
    (pastor : c.churchPastorAt c.needsRecipient c.baptismalPerson.church c.baptismalPerson.assessedAt)
    (own : c.ownNeedOrDesire c.baptismalPerson.person c.needOrDesire c.needsContent c.baptismalPerson.assessedAt)
    (none : Not (ActualNeedsCommunicationByCanon212p2 c)) :
    And (NeedsCommunicationByCanon212p2 c) (Not (ActualNeedsCommunicationByCanon212p2 c)) :=
  And.intro (faithful_may_communicate_needs_to_pastors c pastor own) none
#print axioms worker1_c212p2_permission_without_communication

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p2_unrelated_recipient_not_licensed
    (c : PastoralResponseCase)
    (notPastor : Not (c.churchPastorAt c.needsRecipient c.baptismalPerson.church c.baptismalPerson.assessedAt)) :
    Not (NeedsCommunicationByCanon212p2 c) := fun h => notPastor h.2.1
#print axioms worker1_c212p2_unrelated_recipient_not_licensed

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p2_own_content_required
    (c : PastoralResponseCase)
    (notOwn : Not (c.ownNeedOrDesire c.baptismalPerson.person c.needOrDesire c.needsContent c.baptismalPerson.assessedAt)) :
    Not (NeedsCommunicationByCanon212p2 c) := fun h => notOwn h.2.2
#print axioms worker1_c212p2_own_content_required


-- CIC:212:p3@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p3_qualified_opinion_right_without_required_expression
    (c : PastoralResponseCase) (right : OpinionRightByCanon212p3 c)
    (notRequired : Not (c.circumstancesMakeExpressionADuty c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt))
    (notActed : Not (ActualOpinionExpressionByCanon212p3 c)) :
    And (OpinionRightByCanon212p3 c) (And (Not (OpinionDutyByCanon212p3 c)) (Not (ActualOpinionExpressionByCanon212p3 c))) :=
  ⟨right, fun h => notRequired h.2, notActed⟩
#print axioms worker1_c212p3_qualified_opinion_right_without_required_expression

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p3_required_audience_expression_duty_not_performance
    (c : PastoralResponseCase) (right : OpinionRightByCanon212p3 c)
    (required : c.circumstancesMakeExpressionADuty c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt)
    (none : Not (ActualOpinionExpressionByCanon212p3 c)) :
    And (OpinionDutyByCanon212p3 c) (Not (ActualOpinionExpressionByCanon212p3 c)) :=
  ⟨⟨right, required⟩, none⟩
#print axioms worker1_c212p3_required_audience_expression_duty_not_performance

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p3_dignity_safeguard_required
    (c : PastoralResponseCase)
    (missing : Not (c.personsDignityRespected c.baptismalPerson.person c.opinionContent c.opinionAudience c.baptismalPerson.assessedAt)) :
    Not (OpinionRightByCanon212p3 c) :=
  fun h => missing (opinion_right_preserves_faith_morals_reverence_and_dignity c h).2.2.2
#print axioms worker1_c212p3_dignity_safeguard_required

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c212p3_recipient_scope_required
    (c : PastoralResponseCase)
    (missing : Not (c.recipientInAudience c.opinionRecipient c.baptismalPerson.church c.opinionAudience c.baptismalPerson.assessedAt)) :
    Not (OpinionRightByCanon212p3 c) := fun h => missing h.2.1
#print axioms worker1_c212p3_recipient_scope_required


-- CIC:213:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c213_right_with_no_actual_assistance
    (c : SpiritualGoodsRight)
    (pastor : c.sacredPastorAt c.pastor c.baptismalPerson.church c.baptismalPerson.assessedAt)
    (good : c.spiritualGoodOfChurch c.baptismalPerson.church c.good c.kind)
    (none : Not (ActualSpiritualAssistanceByCanon213 c)) :
    And (SpiritualGoodsByCanon213 c) (Not (ActualSpiritualAssistanceByCanon213 c)) :=
  And.intro (canon213_right_specifies_pastoral_assistance c pastor good) none
#print axioms worker1_c213_right_with_no_actual_assistance

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c213_other_spiritual_goods_included
    (c : SpiritualGoodsRight) (other : c.kind = .otherSpiritualGood)
    (pastor : c.sacredPastorAt c.pastor c.baptismalPerson.church c.baptismalPerson.assessedAt)
    (good : c.spiritualGoodOfChurch c.baptismalPerson.church c.good .otherSpiritualGood) :
    SpiritualGoodsByCanon213 c := by
  apply canon213_right_specifies_pastoral_assistance c pastor
  rw [other]
  exact good
#print axioms worker1_c213_other_spiritual_goods_included

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c213_unrelated_person_not_sacred_pastor_route
    (c : SpiritualGoodsRight)
    (missing : Not (c.sacredPastorAt c.pastor c.baptismalPerson.church c.baptismalPerson.assessedAt)) :
    Not (SpiritualGoodsByCanon213 c) := fun h => missing h.2.1
#print axioms worker1_c213_unrelated_person_not_sacred_pastor_route


-- CIC:214:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c214_approved_rite_right_without_exercise
    (c : WorshipAndSpiritualLife)
    (own : c.ownRiteAt c.baptismalPerson.person c.rite c.baptismalPerson.assessedAt)
    (approved : c.riteApprovedByLegitimatePastors c.baptismalPerson.church c.rite c.baptismalPerson.assessedAt)
    (none : Not (c.worshipAccordingToRite c.baptismalPerson.person c.rite c.baptismalPerson.assessedAt)) :
    And (WorshipRightByCanon214 c) (Not (WorshipExerciseByCanon214 c)) :=
  ⟨⟨CanonLaw.Stage4.BaptismalPersonhood.coherent_baptism_constitutes_person c.baptismalPerson, own, approved⟩, fun h => none h.2⟩
#print axioms worker1_c214_approved_rite_right_without_exercise

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c214_spiritual_life_right_separate_from_rite_approval
    (c : WorshipAndSpiritualLife)
    (proper : c.formProperTo c.baptismalPerson.person c.spiritualForm c.baptismalPerson.assessedAt)
    (consonant : c.spiritualFormConsonantWithChurchDoctrine c.baptismalPerson.church c.spiritualForm c.baptismalPerson.assessedAt)
    (notApproved : Not (c.riteApprovedByLegitimatePastors c.baptismalPerson.church c.rite c.baptismalPerson.assessedAt)) :
    And (SpiritualLifeRightByCanon214 c) (Not (WorshipRightByCanon214 c)) :=
  ⟨⟨CanonLaw.Stage4.BaptismalPersonhood.coherent_baptism_constitutes_person c.baptismalPerson, proper, consonant⟩, fun h => notApproved h.2.2⟩
#print axioms worker1_c214_spiritual_life_right_separate_from_rite_approval

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c214_discordant_form_excluded
    (c : WorshipAndSpiritualLife)
    (missing : Not (c.spiritualFormConsonantWithChurchDoctrine c.baptismalPerson.church c.spiritualForm c.baptismalPerson.assessedAt)) :
    Not (SpiritualLifeRightByCanon214 c) :=
  fun h => missing (spiritual_form_must_remain_consonant_with_doctrine c h)
#print axioms worker1_c214_discordant_form_excluded


-- CIC:215:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c215_freedom_without_founding
    (c : AssociationFreedomCase) (purpose : c.initiativePursues c.initiative c.purpose)
    (none : Not (ActualAssociationActivityByCanon215 c .found)) :
    And (AssociationFreedomByCanon215 c) (Not (ActualAssociationActivityByCanon215 c .found)) :=
  And.intro (faithful_association_right_is_purpose_limited c purpose) none
#print axioms worker1_c215_freedom_without_founding

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c215_unrelated_aim_excluded
    (c : AssociationFreedomCase) (none : Not (c.initiativePursues c.initiative c.purpose)) :
    Not (AssociationFreedomByCanon215 c) := fun h => none h.2
#print axioms worker1_c215_unrelated_aim_excluded

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c215_meeting_without_foundation_event
    (c : AssociationFreedomCase) event time
    (actual : c.baptismalPerson.facts.facts.eventOccurred event time)
    (after : c.baptismalPerson.baptism.occurredAt.tick <= time.tick)
    (before : time.tick <= c.baptismalPerson.assessedAt.tick)
    (meeting : c.actualActivity event c.baptismalPerson.person c.initiative .meet c.purpose)
    (none : Not (ActualAssociationActivityByCanon215 c .found)) :
    And (ActualAssociationActivityByCanon215 c .meet) (Not (ActualAssociationActivityByCanon215 c .found)) :=
  ⟨⟨event, time, actual, after, before, meeting⟩, none⟩
#print axioms worker1_c215_meeting_without_foundation_event


-- CIC:216:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c216_apostolic_right_without_actual_promotion
    (a : ApostolicActionScopeByCanon216)
    (state : a.hasStateAt a.mission.baptismalPerson.person a.faithfulState a.mission.baptismalPerson.assessedAt)
    (scope : a.initiativeAccordingToStateAndCondition a.mission.baptismalPerson.person a.undertaking a.faithfulState
      a.mission.baptismalPerson.condition a.mission.baptismalPerson.assessedAt)
    (none : Not (ActualApostolicActivityByCanon216 a .promote)) :
    And (ScopedApostolicActionRightByCanon216 a) (Not (ActualApostolicActivityByCanon216 a .promote)) :=
  ⟨canon216_faithful_may_promote_or_sustain_scoped_apostolic_action a state scope, none⟩
#print axioms worker1_c216_apostolic_right_without_actual_promotion

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c216_same_undertaking_actual_consent
    (c : CatholicDesignationCase) authority event time
    (undertaking : c.isUndertaking c.undertaking)
    (actual : c.facts.facts.eventOccurred event time)
    (before : time.tick <= c.claimAt.tick)
    (competent : c.competentAuthorityAt authority c.church c.undertaking time)
    (consent : c.consentsToCatholicName event authority c.undertaking c.church)
    (operative : c.consentOperativeAt event c.undertaking c.claimAt) :
    CatholicNameGateByCanon216 c :=
  ⟨undertaking, authority, event, time, actual, before, competent, consent, operative⟩
#print axioms worker1_c216_same_undertaking_actual_consent

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c216_later_consent_excluded
    (c : CatholicDesignationCase)
    (late : forall authority event time,
      c.facts.facts.eventOccurred event time -> c.consentsToCatholicName event authority c.undertaking c.church -> c.claimAt.tick < time.tick) :
    Not (CatholicNameGateByCanon216 c) := by
  intro h
  obtain ⟨authority, event, time, actual, before, _, consent, _⟩ := h.2
  exact Nat.not_lt_of_ge before (late authority event time actual consent)
#print axioms worker1_c216_later_consent_excluded

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c216_actual_unauthorized_claim
    (c : CatholicDesignationCase)
    (undertaking : c.isUndertaking c.undertaking)
    (claim : c.actualCatholicNameClaim c.undertaking c.claimAt)
    (survey : c.consentSurveyComplete) (none : Not (CatholicNameGateByCanon216 c)) :
    UnauthorizedCatholicClaimByCanon216 c :=
  canon216_missing_consent_blocks_catholic_name_claim c undertaking claim survey none
#print axioms worker1_c216_actual_unauthorized_claim


-- CIC:217:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c217_education_right_without_receipt
    (c : ChristianEducationRight) (none : Not (ActualChristianEducationByCanon217 c)) :
    And (ChristianEducationByCanon217 c) (Not (ActualChristianEducationByCanon217 c)) :=
  ⟨CanonLaw.Stage4.BaptismalPersonhood.coherent_baptism_constitutes_person c.baptismalPerson, none⟩
#print axioms worker1_c217_education_right_without_receipt

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c217_qualified_instruction_three_aims
    (c : ChristianEducationRight)
    (instruction : c.christianInstructionFor c.education c.baptismalPerson.person c.baptismalPerson.church c.baptismalPerson.assessedAt)
    (human : c.properlyInstructsToward c.education c.baptismalPerson.person .humanMaturity c.baptismalPerson.assessedAt)
    (know : c.properlyInstructsToward c.education c.baptismalPerson.person .knowSalvationMystery c.baptismalPerson.assessedAt)
    (live : c.properlyInstructsToward c.education c.baptismalPerson.person .liveSalvationMystery c.baptismalPerson.assessedAt) :
    QualifyingChristianEducationByCanon217 c := by
  refine ⟨instruction, ?_⟩
  intro aim
  cases aim
  exact human
  exact know
  exact live
#print axioms worker1_c217_qualified_instruction_three_aims

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c217_missing_living_mystery_aim
    (c : ChristianEducationRight)
    (missing : Not (c.properlyInstructsToward c.education c.baptismalPerson.person .liveSalvationMystery c.baptismalPerson.assessedAt)) :
    Not (QualifyingChristianEducationByCanon217 c) := fun h => missing (h.2 .liveSalvationMystery)
#print axioms worker1_c217_missing_living_mystery_aim


-- CIC:218:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c218_inquiry_freedom_without_expression_or_exercise
    (c : SacredInquiryCase)
    (engaged : c.engagedInSacredDiscipline c.person c.matter c.assessedAt)
    (expertise : c.expertiseInMatter c.person c.matter c.assessedAt)
    (submission : c.observesDueMagisteriumSubmission c.person c.church c.matter .inquiry c.assessedAt)
    (none : Not (ActualSacredInquiryActivityByCanon218 c .inquiry)) :
    And (SacredInquiryFreedomByCanon218 c .inquiry) (Not (ActualSacredInquiryActivityByCanon218 c .inquiry)) :=
  ⟨⟨engaged, expertise, submission, fun impossible => nomatch impossible⟩, none⟩
#print axioms worker1_c218_inquiry_freedom_without_expression_or_exercise

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c218_prudent_expression_qualified
    (c : SacredInquiryCase)
    (engaged : c.engagedInSacredDiscipline c.person c.matter c.assessedAt)
    (expertise : c.expertiseInMatter c.person c.matter c.assessedAt)
    (submission : c.observesDueMagisteriumSubmission c.person c.church c.matter .prudentExpression c.assessedAt)
    (prudence : c.expressionPrudent c.person c.matter c.assessedAt) :
    SacredInquiryFreedomByCanon218 c .prudentExpression :=
  ⟨engaged, expertise, submission, fun _ => prudence⟩
#print axioms worker1_c218_prudent_expression_qualified

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c218_imprudent_expression_excluded
    (c : SacredInquiryCase) (missing : Not (c.expressionPrudent c.person c.matter c.assessedAt)) :
    Not (SacredInquiryFreedomByCanon218 c .prudentExpression) := fun h => missing (h.2.2.2 rfl)
#print axioms worker1_c218_imprudent_expression_excluded

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c218_due_submission_required
    (c : SacredInquiryCase) activity
    (missing : Not (c.observesDueMagisteriumSubmission c.person c.church c.matter activity c.assessedAt)) :
    Not (SacredInquiryFreedomByCanon218 c activity) :=
  fun h => missing (inquiry_right_requires_expertise_and_retains_submission c activity h).2
#print axioms worker1_c218_due_submission_required


-- CIC:219:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c219_actual_coercion_violates_retained_right
    (c : StateOfLifeFreedom)
    (choosing : c.choosingStateOfLife c.baptismalPerson.person c.selectionProcess c.baptismalPerson.assessedAt)
    (coerced : ActualCoercionByCanon219 c) :
    And (FreedomByCanon219 c) (FreedomViolatedByCanon219 c) :=
  ⟨(coercion_not_permitted_in_state_selection c choosing coerced).1,
    coercion_not_permitted_in_state_selection c choosing coerced⟩
#print axioms worker1_c219_actual_coercion_violates_retained_right

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c219_unknown_coercion_not_certified_absent
    (c : StateOfLifeFreedom) (missing : Not c.coercionSurveyComplete) :
    Not (FreedomObservedByCanon219 c) := fun h => missing h.2.1
#print axioms worker1_c219_unknown_coercion_not_certified_absent

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c219_surveyed_freedom_observed
    (c : StateOfLifeFreedom)
    (choosing : c.choosingStateOfLife c.baptismalPerson.person c.selectionProcess c.baptismalPerson.assessedAt)
    (survey : c.coercionSurveyComplete)
    (none : Not (ActualCoercionByCanon219 c)) :
    FreedomObservedByCanon219 c :=
  ⟨⟨CanonLaw.Stage4.BaptismalPersonhood.coherent_baptism_constitutes_person c.baptismalPerson, choosing⟩, survey, none⟩
#print axioms worker1_c219_surveyed_freedom_observed
