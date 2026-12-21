import CanonLaw.Stage4.DecreeResponseTime
import CanonLaw.Stage4.JuridicPatrimony
import CanonLaw.Stage4.CollegialAndJuridicActs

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
