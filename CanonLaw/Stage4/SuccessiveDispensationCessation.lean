import CanonLaw.Stage4.PrivilegeCessation
import CanonLaw.Stage4.PrivilegeDestruction

/-! C.93, local witness in
`data/processed/reconciled-candidate-inventory.json`. Privilege cessation
*methods* are applied analogically to the same identified dispensation;
the dispensation is not classified as a privilege. Each method retains its
own factual conditions. Certain and total motivating-cause cessation is a
separate route. -/
namespace CanonLaw.Stage4.SuccessiveDispensationCessation

open CanonLaw.Ontology

structure SuccessiveDispensationCase where
  dispensation : ActId
  beneficiary : SubjectId
  issuer : SubjectId
  assessedAt : Instant
  successive : ActId → Prop
  motivatingCause : String
  causeCeased : ActId → String → Instant → Prop
  cessationCertain : ActId → String → Instant → Prop
  cessationTotal : ActId → String → Instant → Prop
  personalGrant : ActId → Prop
  deathEvent : EventId
  deathOccurred : EventId → PhysicalPersonId → Instant → Prop
  revocation : ActId
  revokes : ActId → ActId → Prop
  competentRevoker : ActId → ActId → Prop
  notifiedBeneficiary : ActId → SubjectId → Instant → Prop
  renunciation : ActId
  renouncedBy : ActId → SubjectId → ActId → Prop
  mayRenounce : SubjectId → ActId → Prop
  acceptedRenunciation : ActId → Prop
  burdensOthers : ActId → Prop
  legitimatelyPrescribed : ActId → Instant → Prop
  termEnd : Option Instant
  caseLimit : Option Nat
  casesUsed : Nat
  canon142p2Protects : ActId → Prop
  changedCircumstances : ActId → Prop
  competentJudgment : SubjectId → ActId → Prop
  judgedHarmfulOrIllicit : SubjectId → ActId → Prop
  destructionEvent : EventId
  realTarget : CanonLaw.Stage4.PrivilegeDestruction.RealTarget
  attachesTo : ActId → CanonLaw.Stage4.PrivilegeDestruction.RealTarget → Prop
  completelyDestroyed : EventId →
    CanonLaw.Stage4.PrivilegeDestruction.RealTarget → Prop
  issuerPowerExpired : SubjectId → Instant → Prop
  expressExpiryClause : ActId → Prop
  deprivationAct : ActId
  competentlyDeprives : ActId → ActId → Prop
  holderGravelyAbused : SubjectId → ActId → Prop
  warningAct : ActId
  warnedHolder : ActId → SubjectId → ActId → Prop
  warningInVain : ActId → ActId → Prop

inductive AnalogousPrivilegeCessationGround
    (c : SuccessiveDispensationCase) : Prop where
  | personalDeath (person : PhysicalPersonId) :
      c.beneficiary = .physical person → c.personalGrant c.dispensation →
      c.deathOccurred c.deathEvent person c.assessedAt →
      AnalogousPrivilegeCessationGround c
  | revocation : c.revokes c.revocation c.dispensation →
      c.competentRevoker c.revocation c.dispensation →
      c.notifiedBeneficiary c.revocation c.beneficiary c.assessedAt →
      AnalogousPrivilegeCessationGround c
  | renunciation :
      c.renouncedBy c.renunciation c.beneficiary c.dispensation →
      c.mayRenounce c.beneficiary c.dispensation →
      c.acceptedRenunciation c.renunciation →
      AnalogousPrivilegeCessationGround c
  | prescription : c.burdensOthers c.dispensation →
      c.legitimatelyPrescribed c.dispensation c.assessedAt →
      AnalogousPrivilegeCessationGround c
  | termExpired (term : Instant) : c.termEnd = some term →
      term.tick ≤ c.assessedAt.tick →
      ¬ c.canon142p2Protects c.dispensation →
      AnalogousPrivilegeCessationGround c
  | casesExhausted (limit : Nat) : c.caseLimit = some limit →
      limit ≤ c.casesUsed →
      ¬ c.canon142p2Protects c.dispensation →
      AnalogousPrivilegeCessationGround c
  | changedCircumstances : c.changedCircumstances c.dispensation →
      c.competentJudgment c.issuer c.dispensation →
      c.judgedHarmfulOrIllicit c.issuer c.dispensation →
      AnalogousPrivilegeCessationGround c
  | destroyed : c.attachesTo c.dispensation c.realTarget →
      c.completelyDestroyed c.destructionEvent c.realTarget →
      AnalogousPrivilegeCessationGround c
  | issuerExpiryClause : c.issuerPowerExpired c.issuer c.assessedAt →
      c.expressExpiryClause c.dispensation →
      AnalogousPrivilegeCessationGround c
  | deprivation :
      c.holderGravelyAbused c.beneficiary c.dispensation →
      c.warnedHolder c.warningAct c.beneficiary c.dispensation →
      c.warningInVain c.warningAct c.deprivationAct →
      c.competentlyDeprives c.deprivationAct c.dispensation →
      AnalogousPrivilegeCessationGround c

def CertainTotalCauseCessation (c : SuccessiveDispensationCase) : Prop :=
  c.causeCeased c.dispensation c.motivatingCause c.assessedAt ∧
  c.cessationCertain c.dispensation c.motivatingCause c.assessedAt ∧
  c.cessationTotal c.dispensation c.motivatingCause c.assessedAt

inductive CeasedByCanon93 (c : SuccessiveDispensationCase) : Prop where
  | privilegeMethod : c.successive c.dispensation →
      AnalogousPrivilegeCessationGround c → CeasedByCanon93 c
  | motivatingCause : c.successive c.dispensation →
      CertainTotalCauseCessation c → CeasedByCanon93 c

theorem certain_total_loss_of_motivating_cause_ends_successive_dispensation
    (c : SuccessiveDispensationCase)
    (successive : c.successive c.dispensation)
    (ceased : c.causeCeased c.dispensation c.motivatingCause c.assessedAt)
    (certain : c.cessationCertain c.dispensation c.motivatingCause c.assessedAt)
    (total : c.cessationTotal c.dispensation c.motivatingCause c.assessedAt) :
    CeasedByCanon93 c := .motivatingCause successive ⟨ceased, certain, total⟩

theorem non_successive_dispensation_has_no_canon93_cessation_route
    (c : SuccessiveDispensationCase)
    (notSuccessive : ¬ c.successive c.dispensation) :
    ¬ CeasedByCanon93 c := by
  intro cessation
  cases cessation with
  | privilegeMethod successive _ => exact notSuccessive successive
  | motivatingCause successive _ => exact notSuccessive successive

theorem unnotified_revocation_does_not_supply_revocation_method
    (c : SuccessiveDispensationCase)
    (notNotified : ¬ c.notifiedBeneficiary c.revocation
      c.beneficiary c.assessedAt) :
    ¬ (c.revokes c.revocation c.dispensation ∧
      c.competentRevoker c.revocation c.dispensation ∧
      c.notifiedBeneficiary c.revocation c.beneficiary c.assessedAt) :=
  fun route => notNotified route.2.2

end CanonLaw.Stage4.SuccessiveDispensationCessation
