import CanonLaw.Stage4.DecreesAndPrecepts
import CanonLaw.Core.Evidence

/-! C.50, local witness in
`data/processed/reconciled-candidate-inventory.json`. Seeking information
and proofs precedes the identified decree; hearing is required where possible
for persons whose rights may be injured. Seeking does not establish truth. -/
namespace CanonLaw.Stage4.DecreeInvestigation

open CanonLaw.Ontology

structure InvestigationCase where
  decree : CanonLaw.Stage4.DecreesAndPrecepts.DecreeCase
  necessaryInformation : String → Prop
  necessaryProof : EvidenceItem → Prop
  /-- Preparation attributable to the identified issuing authority,
      including duly performed work on its behalf. -/
  soughtInformationAt : SubjectId → ActId → String → Instant → Prop
  soughtProofAt : SubjectId → ActId → EvidenceItem → Instant → Prop
  rightsMayBeInjured : ActId → SubjectId → Prop
  possibleToHear : ActId → SubjectId → Prop
  heardAt : SubjectId → ActId → SubjectId → Instant → Prop

def SoughtBeforeDecree (issuedAt : Instant)
    (sought : Instant → Prop) : Prop :=
  ∃ time, time.tick < issuedAt.tick ∧ sought time

def MeetsCanon50PreparationDuty (c : InvestigationCase) : Prop :=
  (∀ info, c.necessaryInformation info →
    SoughtBeforeDecree c.decree.act.issuedAt
      (c.soughtInformationAt c.decree.act.issuer c.decree.act.identity info)) ∧
  (∀ proof, c.necessaryProof proof →
    SoughtBeforeDecree c.decree.act.issuedAt
      (c.soughtProofAt c.decree.act.issuer c.decree.act.identity proof)) ∧
  (∀ person, c.rightsMayBeInjured c.decree.act.identity person →
    c.possibleToHear c.decree.act.identity person →
    SoughtBeforeDecree c.decree.act.issuedAt
      (c.heardAt c.decree.act.issuer c.decree.act.identity person))

theorem necessary_proof_must_be_sought_before_issuance
    (c : InvestigationCase) (proof : EvidenceItem)
    (prepared : MeetsCanon50PreparationDuty c)
    (necessary : c.necessaryProof proof) :
    ∃ time, time.tick < c.decree.act.issuedAt.tick ∧
      c.soughtProofAt c.decree.act.issuer c.decree.act.identity proof time :=
  prepared.2.1 proof necessary

theorem missed_necessary_information_violates_canon50
    (c : InvestigationCase) (info : String)
    (necessary : c.necessaryInformation info)
    (notSoughtBefore : ¬ SoughtBeforeDecree c.decree.act.issuedAt
      (c.soughtInformationAt c.decree.act.issuer c.decree.act.identity info)) :
    ¬ MeetsCanon50PreparationDuty c := by
  intro prepared
  exact notSoughtBefore (prepared.1 info necessary)

theorem feasible_rights_hearing_must_precede_issuance
    (c : InvestigationCase) (person : SubjectId)
    (prepared : MeetsCanon50PreparationDuty c)
    (injury : c.rightsMayBeInjured c.decree.act.identity person)
    (feasible : c.possibleToHear c.decree.act.identity person) :
    ∃ time, time.tick < c.decree.act.issuedAt.tick ∧
      c.heardAt c.decree.act.issuer c.decree.act.identity person time :=
  prepared.2.2 person injury feasible

theorem impossible_hearing_does_not_block_other_preparation
    (c : InvestigationCase)
    (noHearingsFeasible : ∀ person,
      ¬ c.possibleToHear c.decree.act.identity person)
    (informationSought : ∀ info, c.necessaryInformation info →
      SoughtBeforeDecree c.decree.act.issuedAt
        (c.soughtInformationAt c.decree.act.issuer c.decree.act.identity info))
    (proofsSought : ∀ proof, c.necessaryProof proof →
      SoughtBeforeDecree c.decree.act.issuedAt
        (c.soughtProofAt c.decree.act.issuer c.decree.act.identity proof)) :
    MeetsCanon50PreparationDuty c := by
  refine ⟨informationSought, proofsSought, ?_⟩
  intro person _ feasible
  exact False.elim (noHearingsFeasible person feasible)

end CanonLaw.Stage4.DecreeInvestigation
