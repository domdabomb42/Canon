import CanonLaw.Stage4.AdministrativeActs

/-! C.91, local witness in
`data/processed/reconciled-candidate-inventory.json`. This concerns the
exercise of already held dispensing power; competence to dispense remains
separate under c.85. An express contrary finding is not inferred from an
unknown or unsurveyed witness. -/
namespace CanonLaw.Stage4.DispensationTerritory

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

structure TerritorialDispensationCase where
  dispensation : DispensationCase
  holder : SubjectId
  holderIsIssuer : holder = dispensation.act.issuer
  recipient : SubjectId
  recipientIsBeneficiary : recipient = dispensation.act.beneficiary
  holderTerritory : TerritoryId
  locationAt : SubjectId → Instant → TerritoryId → Prop
  subjectOf : SubjectId → SubjectId → Prop
  traveler : SubjectId → Instant → Prop
  selectedContrary : Option WitnessId
  expresslyProhibitsTravelerDispensation : WitnessId → SubjectId → TerritoryId → Prop
  contrarySurveyComplete : Prop

def HasEstablishedExpressContrary (c : TerritorialDispensationCase) : Prop :=
  ∃ witness, c.selectedContrary = some witness ∧
    c.expresslyProhibitsTravelerDispensation witness c.holder c.holderTerritory

inductive MayExerciseDispensingPowerByCanon91
    (c : TerritorialDispensationCase) : Prop where
  | subject :
      authorityGround c.dispensation →
      c.subjectOf c.holder c.recipient →
      MayExerciseDispensingPowerByCanon91 c
  | travelerPresent :
      authorityGround c.dispensation →
      c.traveler c.recipient c.dispensation.act.issuedAt →
      c.locationAt c.recipient c.dispensation.act.issuedAt
        c.holderTerritory →
      c.contrarySurveyComplete →
      ¬ HasEstablishedExpressContrary c →
      MayExerciseDispensingPowerByCanon91 c
  | self :
      authorityGround c.dispensation →
      c.recipient = c.holder →
      MayExerciseDispensingPowerByCanon91 c

theorem power_over_subject_independent_of_both_locations
    (c : TerritorialDispensationCase)
    (power : authorityGround c.dispensation)
    (subject : c.subjectOf c.holder c.recipient) :
    MayExerciseDispensingPowerByCanon91 c :=
  .subject power subject

theorem present_traveler_requires_completed_contrary_survey
    (c : TerritorialDispensationCase)
    (power : authorityGround c.dispensation)
    (traveler : c.traveler c.recipient c.dispensation.act.issuedAt)
    (present : c.locationAt c.recipient c.dispensation.act.issuedAt
      c.holderTerritory)
    (survey : c.contrarySurveyComplete)
    (noContrary : ¬ HasEstablishedExpressContrary c) :
    MayExerciseDispensingPowerByCanon91 c :=
  .travelerPresent power traveler present survey noContrary

theorem self_dispensation_uses_existing_power
    (c : TerritorialDispensationCase)
    (power : authorityGround c.dispensation)
    (self : c.recipient = c.holder) :
    MayExerciseDispensingPowerByCanon91 c :=
  .self power self

theorem absence_of_power_blocks_all_canon91_routes
    (c : TerritorialDispensationCase)
    (noPower : ¬ authorityGround c.dispensation) :
    ¬ MayExerciseDispensingPowerByCanon91 c := by
  intro route
  cases route with
  | subject power _ => exact noPower power
  | travelerPresent power _ _ _ _ => exact noPower power
  | self power _ => exact noPower power

theorem identified_contrary_blocks_traveler_route
    (c : TerritorialDispensationCase)
    (contrary : HasEstablishedExpressContrary c) :
    ¬ (authorityGround c.dispensation ∧
      c.traveler c.recipient c.dispensation.act.issuedAt ∧
      c.locationAt c.recipient c.dispensation.act.issuedAt
        c.holderTerritory ∧ c.contrarySurveyComplete ∧
      ¬ HasEstablishedExpressContrary c) := by
  intro route
  exact route.2.2.2.2 contrary

end CanonLaw.Stage4.DispensationTerritory
