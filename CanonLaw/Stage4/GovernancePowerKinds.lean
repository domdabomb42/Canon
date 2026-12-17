import CanonLaw.Stage4.ExecutiveSubdelegation

/-! C.135 §§1–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. The three power kinds
are distinct; legislative and judicial delegation have different exceptions. -/
namespace CanonLaw.Stage4.GovernancePowerKinds

open CanonLaw.Ontology
open CanonLaw.Stage4.Governance

theorem governance_power_is_legislative_executive_or_judicial
    (kind : PowerKind) :
    kind = .legislative ∨ kind = .executive ∨ kind = .judicial := by
  cases kind with
  | legislative => exact Or.inl rfl
  | executive => exact Or.inr (Or.inl rfl)
  | judicial => exact Or.inr (Or.inr rfl)

theorem legislative_and_judicial_powers_are_distinct :
    PowerKind.legislative ≠ PowerKind.judicial := by
  decide

inductive LegislativeRank where | supreme | lower deriving DecidableEq

structure LegislativeExerciseCase where
  facts : CoherentFacts
  act : ActId
  issuer : SubjectId
  actor : facts.facts.participant act issuer .actor
  law : VersionId
  legislativeActFor : ActId → VersionId → Prop
  identifiedLaw : legislativeActFor act law
  rank : LegislativeRank
  delegated : Prop
  expressLawAllowsDelegation : VersionId → Prop
  selectedDelegationLaw : Option VersionId
  delegationSurveyComplete : Prop
  prescribedManner : ActId → Prop
  issuedContraryToHigherLaw : VersionId → Prop

def ExpressDelegationExceptionByCanon135p2
    (c : LegislativeExerciseCase) : Prop :=
  ∃ law, c.selectedDelegationLaw = some law ∧
    c.expressLawAllowsDelegation law

inductive InvalidLegislativeExerciseByCanon135p2
    (c : LegislativeExerciseCase) : Prop where
  | manner : ¬ c.prescribedManner c.act →
      InvalidLegislativeExerciseByCanon135p2 c
  | lowerDelegation : c.rank = .lower → c.delegated →
      c.delegationSurveyComplete →
      ¬ ExpressDelegationExceptionByCanon135p2 c →
      InvalidLegislativeExerciseByCanon135p2 c
  | contraryToHigherLaw : c.rank = .lower →
      c.issuedContraryToHigherLaw c.law →
      InvalidLegislativeExerciseByCanon135p2 c

theorem lower_legislator_without_express_law_cannot_delegate_validly
    (c : LegislativeExerciseCase)
    (lower : c.rank = .lower) (delegated : c.delegated)
    (surveyed : c.delegationSurveyComplete)
    (noExpress : ¬ ExpressDelegationExceptionByCanon135p2 c) :
    InvalidLegislativeExerciseByCanon135p2 c :=
  .lowerDelegation lower delegated surveyed noExpress

theorem higher_law_conflict_invalidates_lower_legislative_act
    (c : LegislativeExerciseCase)
    (lower : c.rank = .lower)
    (contrary : c.issuedContraryToHigherLaw c.law) :
    InvalidLegislativeExerciseByCanon135p2 c :=
  .contraryToHigherLaw lower contrary

theorem supreme_legislator_avoids_lower_rank_routes
    (c : LegislativeExerciseCase) (supreme : c.rank = .supreme)
    (manner : c.prescribedManner c.act) :
    ¬ InvalidLegislativeExerciseByCanon135p2 c := by
  intro invalid
  cases invalid with
  | manner absent => exact absent manner
  | lowerDelegation lower _ _ _ => rw [supreme] at lower; cases lower
  | contraryToHigherLaw lower _ => rw [supreme] at lower; cases lower

structure JudicialExerciseCase where
  facts : CoherentFacts
  act : ActId
  judge : SubjectId
  actor : facts.facts.participant act judge .actor
  judgeOrCollege : SubjectId → Prop
  identifiedJudge : judgeOrCollege judge
  delegated : Prop
  preparatoryToDecreeOrSentence : ActId → Prop
  mannerPrescribedByLaw : ActId → Prop

inductive InvalidJudicialExerciseByCanon135p3
    (c : JudicialExerciseCase) : Prop where
  | wrongManner : ¬ c.mannerPrescribedByLaw c.act →
      InvalidJudicialExerciseByCanon135p3 c
  | nonpreparatoryDelegation : c.delegated →
      ¬ c.preparatoryToDecreeOrSentence c.act →
      InvalidJudicialExerciseByCanon135p3 c

theorem nonpreparatory_judicial_delegation_is_invalid
    (c : JudicialExerciseCase)
    (delegated : c.delegated)
    (notPreparatory : ¬ c.preparatoryToDecreeOrSentence c.act) :
    InvalidJudicialExerciseByCanon135p3 c :=
  .nonpreparatoryDelegation delegated notPreparatory

theorem preparatory_delegation_avoids_this_judicial_bar
    (c : JudicialExerciseCase)
    (proper : c.mannerPrescribedByLaw c.act)
    (preparatory : c.preparatoryToDecreeOrSentence c.act) :
    ¬ InvalidJudicialExerciseByCanon135p3 c := by
  intro invalid
  cases invalid with
  | wrongManner absent => exact absent proper
  | nonpreparatoryDelegation _ absent => exact absent preparatory

end CanonLaw.Stage4.GovernancePowerKinds
