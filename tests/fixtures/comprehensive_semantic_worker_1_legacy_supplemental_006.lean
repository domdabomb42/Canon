import CanonLaw.Stage4.AcquiredRightsTransition
import CanonLaw.Stage4.CollegialAndJuridicActs
import CanonLaw.Stage4.DecreeResponseTime
import CanonLaw.Stage4.JuridicPatrimony
import CanonLaw.Stage4.LawPromulgationAndForce

open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c123_private_right_classified_as_good_statute_route
    (c : ExtinctionAllocationCase) (id : AssetId) w p
    (extinct : ExtinctionEstablished c)
    (owned : c.patrimony.belongsTo (.right id) c.entity.identity c.before)
    (privateStatus : c.entity.publicity = .privateEntity)
    (classified : c.privateRightIncludedAsGood id)
    (survey : c.destinationSurveyComplete (.right id))
    (rule : PrivateDestinationRule c (.right id) w)
    (named : c.designatesSuccessor w (.right id) p)
    (resolved : c.destinationResolved (.right id) p) :
    PrivateSuccessorByCanon123 c (.right id) p :=
  .statute w p extinct owned privateStatus classified survey rule named resolved
#print axioms worker1_c123_private_right_classified_as_good_statute_route

open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c123_same_private_right_without_good_classification_no_route
    (c : ExtinctionAllocationCase) (id : AssetId) p
    (_privateStatus : c.entity.publicity = .privateEntity)
    (notClassified : ¬ c.privateRightIncludedAsGood id) :
    ¬ PrivateSuccessorByCanon123 c (.right id) p := by
  intro succeeds
  cases succeeds with
  | statute w p extinct owned privateStatus covered survey rule named resolved =>
    exact notClassified covered
#print axioms worker1_c123_same_private_right_without_good_classification_no_route

open CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c128_juridic_fault_required_positive
    (c : DamageCase) (kind : c.kind = .juridic)
    (_reading : c.reading = .faultRequired)
    (unlawful : c.illegitimateAct c.act.id c.actor)
    (fault : c.dolus c.act.id c.actor ∨ c.culpa c.act.id c.actor)
    (caused : c.damageCausedBy c.act.id c.actor c.victim c.damage) :
    ReparationDutyByCanon128 c :=
  juridic_damage_requires_reparation_with_fault c kind unlawful fault caused
#print axioms worker1_c128_juridic_fault_required_positive

open CanonLaw.Ontology CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c128_other_actor_victim_damage_do_not_supply_own_duty
    (c : DamageCase) (otherActor otherVictim : SubjectId) (otherDamage : String)
    (_otherActor : otherActor ≠ c.actor)
    (_otherVictim : otherVictim ≠ c.victim)
    (_otherDamage : otherDamage ≠ c.damage)
    (_otherCaused : c.damageCausedBy c.act.id otherActor otherVictim otherDamage)
    (noOwnDamage : ¬ c.damageCausedBy c.act.id c.actor c.victim c.damage) :
    ¬ ReparationDutyByCanon128 c :=
  fun duty => noOwnDamage (repair_duty_requires_this_act_to_cause_damage c duty)
#print axioms worker1_c128_other_actor_victim_damage_do_not_supply_own_duty


open CanonLaw.Stage4.DecreeResponseTime CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c57p3_juridic_omission_fault_required_same_authority
    (c : ResponseDamageCase) r t
    (presumed : PresumedNegativeForFurtherRecourseByCanon57p2 c.response r t)
    (kind : c.damage.kind = .juridic) (reading : c.damage.reading = .faultRequired)
    (unlawful : c.damage.illegitimateAct c.response.omissionAct c.response.authority)
    (fault : c.damage.dolus c.response.omissionAct c.response.authority ∨
      c.damage.culpa c.response.omissionAct c.response.authority)
    (caused : c.damage.damageCausedBy c.response.omissionAct c.response.authority c.damage.victim c.damage.damage) :
    DutyToProvideByCanon57p1 c.response ∧ ReparationDutyByCanon128 c.damage := by
  rw [← c.sameOmissionAct,← c.sameResponsibleAuthority] at unlawful fault caused
  exact culpable_juridic_omission_keeps_canon128_reparation_duty
    c r t presumed kind reading unlawful fault caused
#print axioms worker1_c57p3_juridic_omission_fault_required_same_authority

open CanonLaw.Stage4.DecreeResponseTime CanonLaw.Stage4.CollegialAndJuridicActs in
theorem worker1_c57p3_juridic_omission_no_fault_issue_duty_remains
    (c : ResponseDamageCase) r t
    (presumed : PresumedNegativeForFurtherRecourseByCanon57p2 c.response r t)
    (_kind : c.damage.kind = .juridic) (reading : c.damage.reading = .faultRequired)
    (noDolus : ¬ c.damage.dolus c.response.omissionAct c.response.authority)
    (noCulpa : ¬ c.damage.culpa c.response.omissionAct c.response.authority) :
    DutyToProvideByCanon57p1 c.response ∧ ¬ ReparationDutyByCanon128 c.damage := by
  rw [← c.sameOmissionAct,← c.sameResponsibleAuthority] at noDolus noCulpa
  exact issue_duty_remains_without_fault_required_reparation
    c r t presumed reading noDolus noCulpa
#print axioms worker1_c57p3_juridic_omission_no_fault_issue_duty_remains

open CanonLaw.Ontology CanonLaw.BookI.Canon4 CanonLaw.Stage4.AcquiredRightsTransition in
theorem worker1_legacy_c4_independent_right_without_grant_or_use
    (c : TransitionTitleCase) (prior : c.existedBefore c.title c.transition)
    (valid : c.validBefore c.title c.transition) (notRevoked : ¬ c.priorRevoked c.title c.transition)
    (noExpress : NoExpressRevocation c) (right : c.acquiredRight c.title)
    (noGrant : ¬ c.apostolicGrant c.title) (_notUsed : ¬ c.inUse c.title c.transition) :
    ProtectedByCanon4 .independentRights c ∧ ¬ ProtectedByCanon4 .sharedConditions c := by
  refine ⟨⟨prior,valid,notRevoked,noExpress,Or.inl right⟩,?_⟩
  rintro ⟨_,_,_,_,shared | privilege⟩
  · exact noGrant shared.2.1
  · exact noGrant privilege.2.1
#print axioms worker1_legacy_c4_independent_right_without_grant_or_use

open CanonLaw.Ontology CanonLaw.BookI.Canon4 CanonLaw.Stage4.AcquiredRightsTransition in
theorem worker1_legacy_c4_shared_right_with_grant_and_use
    (c : TransitionTitleCase) (prior : c.existedBefore c.title c.transition)
    (valid : c.validBefore c.title c.transition) (notRevoked : ¬ c.priorRevoked c.title c.transition)
    (noExpress : NoExpressRevocation c) (right : c.acquiredRight c.title)
    (grant : c.apostolicGrant c.title) (use : c.inUse c.title c.transition) :
    ProtectedByCanon4 .sharedConditions c ∧ ProtectedByCanon4 .independentRights c :=
  let shared : ProtectedByCanon4 .sharedConditions c := ⟨prior,valid,notRevoked,noExpress,Or.inl ⟨right,grant,use⟩⟩
  ⟨shared, shared_conditions_protection_implies_independent_protection c shared⟩
#print axioms worker1_legacy_c4_shared_right_with_grant_and_use

open CanonLaw.Ontology CanonLaw.BookI.Canon4 CanonLaw.Stage4.AcquiredRightsTransition in
theorem worker1_legacy_c4_shared_reading_missing_use_blocks_both_routes
    (c : TransitionTitleCase) (_grant : c.apostolicGrant c.title) (notUsed : ¬ c.inUse c.title c.transition) :
    ¬ ProtectedByCanon4 .sharedConditions c := by
  rintro ⟨_,_,_,_,right | privilege⟩
  · exact notUsed right.2.2
  · exact notUsed privilege.2.2
#print axioms worker1_legacy_c4_shared_reading_missing_use_blocks_both_routes

open CanonLaw.Ontology CanonLaw.BookI.Canon4 CanonLaw.Stage4.AcquiredRightsTransition in
theorem worker1_legacy_c4_privilege_route_preserved_under_either_reading
    (c : TransitionTitleCase) (prior : c.existedBefore c.title c.transition)
    (valid : c.validBefore c.title c.transition) (notRevoked : ¬ c.priorRevoked c.title c.transition)
    (noExpress : NoExpressRevocation c) (privilege : PrivilegeRoute c) :
    ∀ reading, ProtectedByCanon4 reading c :=
  fun _ => ⟨prior,valid,notRevoked,noExpress,Or.inr privilege⟩
#print axioms worker1_legacy_c4_privilege_route_preserved_under_either_reading

open CanonLaw.Ontology CanonLaw.BookI.Canon4 CanonLaw.Stage4.AcquiredRightsTransition in
theorem worker1_legacy_c4_missing_prior_validity_blocks_both_readings
    (c : TransitionTitleCase) (expired : ¬ c.validBefore c.title c.transition) :
    ∀ reading, ¬ ProtectedByCanon4 reading c := by
  intro reading protection
  exact expired protection.2.1
#print axioms worker1_legacy_c4_missing_prior_validity_blocks_both_readings

open CanonLaw.Ontology CanonLaw.BookI.Canon4 CanonLaw.Stage4.AcquiredRightsTransition in
theorem worker1_legacy_c4_unselected_express_revocation_blocks_every_branch
    (c : TransitionTitleCase) (version : VersionId) (_unselected : c.selectedRevocation = none)
    (revocation : c.expressCodeRevocation version c.title) : ∀ reading, ¬ ProtectedByCanon4 reading c :=
  fun _ protection => protection.2.2.2.1.2 version revocation
#print axioms worker1_legacy_c4_unselected_express_revocation_blocks_every_branch

open CanonLaw.Ontology CanonLaw.BookI.Canon4 CanonLaw.Stage4.AcquiredRightsTransition in
theorem worker1_legacy_c4_no_protection_does_not_select_an_outcome
    (reading : Reading) (c : TransitionTitleCase) (other : Title)
    (unprotected : ¬ ProtectedByCanon4 reading c) :
    IntactByCanon4 reading c none ∧ IntactByCanon4 reading c (some other) :=
  ⟨fun protection => False.elim (unprotected protection),fun protection => False.elim (unprotected protection)⟩
#print axioms worker1_legacy_c4_no_protection_does_not_select_an_outcome

open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce CanonLaw.Stage4.TemporalLawNorms in
theorem worker1_legacy_c8_nature_priority_at_same_promulgation
    (c : Canon8Case) term (published : PromulgatedByCanon8 c) (reach : c.reach = .universal)
    (nature : c.natureImmediatelyBinds c.version) (survey : c.specialTermSurveyComplete)
    (_term : c.specialTerm = some term) (choice : c.immediateSpecialConflictResolution = some .naturePriority) :
    PromulgatedAt c.promulgation c.version c.promulgatedAt ∧
    ForceBeginsByCanon8 c c.promulgatedAt ∧ InForceByCanon8 c c.promulgatedAt := by
  have starts : ForceBeginsByCanon8 c c.promulgatedAt := .universalImmediate published reach nature survey (Or.inr choice)
  exact ⟨⟨c.instrument,c.event,c.belongs,c.publicEvent,c.occurred⟩,starts,⟨c.promulgatedAt,starts,Nat.le_refl _⟩⟩
#print axioms worker1_legacy_c8_nature_priority_at_same_promulgation

open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c8_nature_priority_excludes_later_competing_start
    (c : Canon8Case) term (reach : c.reach = .universal) (nature : c.natureImmediatelyBinds c.version)
    (choice : c.immediateSpecialConflictResolution = some .naturePriority)
    (later : c.promulgatedAt.tick < term.tick) : ¬ ForceBeginsByCanon8 c term := by
  intro starts
  cases starts with
  | universalImmediate _ _ _ _ _ => exact (Nat.lt_irrefl _) later
  | universalSpecial _ _ _ _ _ _ priority =>
    rcases priority with notNature | express
    · exact notNature nature
    · rw [choice] at express
      cases express
  | universalDefault _ _ notNature _ _ => exact notNature nature
  | particularSpecial _ _ particular _ _ _ => rw [reach] at particular; cases particular
  | particularDefault _ particular _ _ => rw [reach] at particular; cases particular
#print axioms worker1_legacy_c8_nature_priority_excludes_later_competing_start

open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c8_no_universal_force_before_same_promulgation
    (c : Canon8Case) query (reach : c.reach = .universal)
    (before : query.tick < c.promulgatedAt.tick) : ¬ InForceByCanon8 c query := by
  rintro ⟨start,starts,byQuery⟩
  exact (Nat.not_lt_of_ge (Nat.le_trans (universal_force_cannot_precede_promulgation c start reach starts) byQuery)) before
#print axioms worker1_legacy_c8_no_universal_force_before_same_promulgation

open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c8_express_priority_no_earlier_force_despite_nature
    (c : Canon8Case) term query (reach : c.reach = .universal) (nature : c.natureImmediatelyBinds c.version)
    (selected : c.specialTerm = some term) (choice : c.immediateSpecialConflictResolution = some .expressTermPriority)
    (before : query.tick < term.tick) : ¬ InForceByCanon8 c query := by
  rintro ⟨start,starts,byQuery⟩
  cases starts with
  | universalImmediate _ _ _ _ priority =>
    rcases priority with silent | natureChoice
    · rw [selected] at silent
      cases silent
    · rw [choice] at natureChoice
      cases natureChoice
  | universalSpecial _ _ _ actual _ _ _ =>
    rw [selected] at actual
    have equal := Option.some.inj actual
    rw [← equal] at byQuery
    exact (Nat.not_lt_of_ge byQuery) before
  | universalDefault _ _ notNature _ _ => exact notNature nature
  | particularSpecial _ _ particular _ _ _ => rw [reach] at particular; cases particular
  | particularDefault _ particular _ _ => rw [reach] at particular; cases particular
#print axioms worker1_legacy_c8_express_priority_no_earlier_force_despite_nature
