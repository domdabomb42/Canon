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
  grantedAt : Instant
  assessedAt : Instant
  dispensationGranted : ActId → SubjectId → SubjectId → Instant → Prop
  actualGrant : dispensationGranted dispensation issuer beneficiary grantedAt
  grantBeforeAssessment : grantedAt.tick ≤ assessedAt.tick
  successive : ActId → Prop
  motivatingCause : String
  motivatingCauseOf : ActId → String → Prop
  actualMotivatingCause : motivatingCauseOf dispensation motivatingCause
  causeCeased : ActId → String → Instant → Prop
  cessationCertain : ActId → String → Instant → Prop
  cessationTotal : ActId → String → Instant → Prop
  personalGrant : ActId → Prop
  personalExtinctionEvent : EventId
  personalExtinctionAt : Instant
  personExtinguished : EventId → SubjectId → Instant → Prop
  revocation : ActId
  revocationIssuer : SubjectId
  revokedAt : Instant
  revokes : ActId → ActId → Prop
  competentRevoker : SubjectId → ActId → Instant → Prop
  revocationIssuedBy : ActId → SubjectId → Instant → Prop
  notifiedBeneficiary : ActId → SubjectId → Instant → Prop
  renunciation : ActId
  renouncedAt : Instant
  renouncedBy : ActId → SubjectId → ActId → Instant → Prop
  mayRenounce : SubjectId → ActId → Prop
  acceptedRenunciationBy : ActId → SubjectId → Instant → Prop
  competentAcceptor : SubjectId → ActId → Instant → Prop
  burdensOthers : ActId → Prop
  legitimatelyPrescribed : ActId → Instant → Prop
  termEnd : ActId → Instant → Prop
  caseLimit : ActId → Nat → Prop
  casesUsed : List ActId
  usedCasesDistinct : casesUsed.Nodup
  completedCaseOf : ActId → ActId → Instant → Prop
  completeCases : ∀ used, used ∈ casesUsed ↔ completedCaseOf used dispensation assessedAt
  canon142p2Protects : ActId → Prop
  changeEvent : EventId
  changedAt : Instant
  changedCircumstances : EventId → ActId → Instant → Prop
  judgment : ActId
  judgmentAuthority : SubjectId
  judgedAt : Instant
  competentJudgment : SubjectId → ActId → Instant → Prop
  actualJudgment : ActId → SubjectId → Instant → Prop
  judgedHarmfulOrIllicitBecauseOfChange : ActId → ActId → EventId → Prop
  destructionEvent : EventId
  destroyedAt : Instant
  realTarget : CanonLaw.Stage4.PrivilegeDestruction.RealTarget
  attachesTo : ActId → CanonLaw.Stage4.PrivilegeDestruction.RealTarget → Prop
  completelyDestroyed : EventId →
    CanonLaw.Stage4.PrivilegeDestruction.RealTarget → Instant → Prop
  inForceBeforeDestruction : ActId → Instant → Prop
  issuerPowerExpired : SubjectId → ActId → Instant → Prop
  expressExpiryClause : ActId → Prop
  expiryClauseTerminates : ActId → Instant → Prop
  deprivationAct : ActId
  deprivationAt : Instant
  competentlyDeprives : ActId → ActId → Instant → Prop
  graveAbuse : EventId
  graveAbuseAt : Instant
  holderGravelyAbused : EventId → SubjectId → ActId → Instant → Prop
  warningAct : ActId
  warningAt : Instant
  warnedHolder : ActId → SubjectId → ActId → Instant → Prop
  warningInVain : ActId → EventId → Prop

inductive AnalogousPrivilegeCessationGround
    (c : SuccessiveDispensationCase) : Prop where
  | personalExtinction :
      c.personalGrant c.dispensation →
      c.personExtinguished c.personalExtinctionEvent c.beneficiary c.personalExtinctionAt →
      c.grantedAt.tick ≤ c.personalExtinctionAt.tick →
      c.personalExtinctionAt.tick ≤ c.assessedAt.tick →
      AnalogousPrivilegeCessationGround c
  | revocation (noticeAt : Instant) :
      c.revocation ≠ c.dispensation →
      c.revokes c.revocation c.dispensation →
      c.revocationIssuedBy c.revocation c.revocationIssuer c.revokedAt →
      c.competentRevoker c.revocationIssuer c.dispensation c.revokedAt →
      c.notifiedBeneficiary c.revocation c.beneficiary noticeAt →
      c.grantedAt.tick ≤ c.revokedAt.tick →
      c.revokedAt.tick ≤ noticeAt.tick →
      noticeAt.tick ≤ c.assessedAt.tick →
      AnalogousPrivilegeCessationGround c
  | renunciation (authority : SubjectId) (acceptedAt : Instant) :
      c.renouncedBy c.renunciation c.beneficiary c.dispensation c.renouncedAt →
      c.mayRenounce c.beneficiary c.dispensation →
      c.acceptedRenunciationBy c.renunciation authority acceptedAt →
      c.competentAcceptor authority c.dispensation acceptedAt →
      c.grantedAt.tick ≤ c.renouncedAt.tick →
      c.renouncedAt.tick ≤ acceptedAt.tick →
      acceptedAt.tick ≤ c.assessedAt.tick →
      AnalogousPrivilegeCessationGround c
  | prescription : c.burdensOthers c.dispensation →
      c.legitimatelyPrescribed c.dispensation c.assessedAt →
      AnalogousPrivilegeCessationGround c
  | termExpired (term : Instant) :
      c.termEnd c.dispensation term →
      c.grantedAt.tick ≤ term.tick →
      term.tick ≤ c.assessedAt.tick →
      ¬ c.canon142p2Protects c.dispensation →
      AnalogousPrivilegeCessationGround c
  | casesExhausted (limit : Nat) : c.caseLimit c.dispensation limit →
      limit ≤ c.casesUsed.length →
      ¬ c.canon142p2Protects c.dispensation →
      AnalogousPrivilegeCessationGround c
  | changedCircumstances :
      c.changedCircumstances c.changeEvent c.dispensation c.changedAt →
      c.grantedAt.tick < c.changedAt.tick →
      c.changedAt.tick ≤ c.judgedAt.tick →
      c.judgedAt.tick ≤ c.assessedAt.tick →
      c.competentJudgment c.judgmentAuthority c.dispensation c.judgedAt →
      c.actualJudgment c.judgment c.judgmentAuthority c.judgedAt →
      c.judgedHarmfulOrIllicitBecauseOfChange c.judgment c.dispensation c.changeEvent →
      AnalogousPrivilegeCessationGround c
  | destroyed : c.attachesTo c.dispensation c.realTarget →
      c.completelyDestroyed c.destructionEvent c.realTarget c.destroyedAt →
      c.grantedAt.tick ≤ c.destroyedAt.tick →
      c.destroyedAt.tick ≤ c.assessedAt.tick →
      c.inForceBeforeDestruction c.dispensation c.destroyedAt →
      AnalogousPrivilegeCessationGround c
  | issuerExpiryClause (expiryAt : Instant) :
      c.issuerPowerExpired c.issuer c.dispensation expiryAt →
      c.expressExpiryClause c.dispensation →
      c.expiryClauseTerminates c.dispensation expiryAt →
      c.grantedAt.tick ≤ expiryAt.tick →
      expiryAt.tick ≤ c.assessedAt.tick →
      AnalogousPrivilegeCessationGround c
  | deprivation :
      c.warnedHolder c.warningAct c.beneficiary c.dispensation c.warningAt →
      c.holderGravelyAbused c.graveAbuse c.beneficiary c.dispensation c.graveAbuseAt →
      c.warningInVain c.warningAct c.graveAbuse →
      c.competentlyDeprives c.deprivationAct c.dispensation c.deprivationAt →
      c.grantedAt.tick ≤ c.warningAt.tick →
      c.warningAt.tick < c.graveAbuseAt.tick →
      c.graveAbuseAt.tick ≤ c.deprivationAt.tick →
      c.deprivationAt.tick ≤ c.assessedAt.tick →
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
    (notNotified : ∀ t, ¬ c.notifiedBeneficiary c.revocation c.beneficiary t) :
    ¬ (∃ t, c.revokes c.revocation c.dispensation ∧
      c.competentRevoker c.revocationIssuer c.dispensation c.revokedAt ∧
      c.notifiedBeneficiary c.revocation c.beneficiary t) := by
  intro route
  rcases route with ⟨t, _, _, notice⟩
  exact notNotified t notice

end CanonLaw.Stage4.SuccessiveDispensationCessation
