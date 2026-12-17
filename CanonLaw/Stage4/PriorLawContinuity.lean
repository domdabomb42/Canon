import CanonLaw.Sources.Identity
import CanonLaw.BookI.Canon3

/-! Cc.2–3, local witness in
`data/processed/reconciled-candidate-inventory.json`. These preserve the
specified pre-Code state against the effect of this Code only. They do not
certify a present legislative version or supply an interpretation of
contrariety. -/
namespace CanonLaw.Stage4.PriorLawContinuity

open CanonLaw.Ontology

structure LiturgicalLawCase where
  law : VersionId
  liturgical : VersionId → Prop
  inForceBeforeCode : VersionId → Prop
  contraryToCode : VersionId → Prop

inductive ContinuesByCanon2 (c : LiturgicalLawCase) : Prop where
  | preserved :
      c.liturgical c.law →
      c.inForceBeforeCode c.law →
      ¬ c.contraryToCode c.law →
      ContinuesByCanon2 c

theorem prior_noncontrary_liturgical_law_retains_its_force
    (c : LiturgicalLawCase)
    (liturgical : c.liturgical c.law)
    (prior : c.inForceBeforeCode c.law)
    (notContrary : ¬ c.contraryToCode c.law) :
    ContinuesByCanon2 c :=
  .preserved liturgical prior notContrary

theorem unknown_prior_force_does_not_establish_canon2_continuity
    (c : LiturgicalLawCase)
    (noEstablishedPrior : ¬ c.inForceBeforeCode c.law) :
    ¬ ContinuesByCanon2 c := by
  intro continuation
  cases continuation with
  | preserved _ prior _ => exact noEstablishedPrior prior

theorem established_contrariety_blocks_only_canon2_preservation_route
    (c : LiturgicalLawCase)
    (contrary : c.contraryToCode c.law) :
    ¬ ContinuesByCanon2 c := by
  intro continuation
  cases continuation with
  | preserved _ _ notContrary => exact notContrary contrary

structure AgreementCase where
  agreement : InstrumentId
  maker : InstitutionId
  apostolicSee : InstitutionId
  counterparty : InstitutionId
  politicalSociety : InstitutionId → Prop
  enteredInto : InstrumentId → InstitutionId → InstitutionId → Prop
  inForceBeforeCode : InstrumentId → Prop
  priorTerms : InstrumentId → String
  contraryCodePrescript : VersionId → InstrumentId → Prop

structure AgreementCodeOutcome where
  effect : CanonLaw.BookI.Canon3.CodeEffect
  terms : String

def unchangedAgreementOutcome (c : AgreementCase) : AgreementCodeOutcome :=
  ⟨⟨false, false, true⟩, c.priorTerms c.agreement⟩

/-- Preservation is of this agreement's prior force and exact supplied
terms, notwithstanding a contrary Code prescript. -/
inductive PreservedAgreementByCanon3 (c : AgreementCase) :
    String → Prop where
  | apostolicAgreement :
      c.maker = c.apostolicSee →
      c.politicalSociety c.counterparty →
      c.enteredInto c.agreement c.maker c.counterparty →
      c.inForceBeforeCode c.agreement →
      PreservedAgreementByCanon3 c (c.priorTerms c.agreement)

def Canon3Outcome (c : AgreementCase)
    (outcome : AgreementCodeOutcome) : Prop :=
  PreservedAgreementByCanon3 c outcome.terms ∧
    outcome = unchangedAgreementOutcome c

theorem apostolic_political_agreement_preserves_exact_prior_terms
    (c : AgreementCase)
    (maker : c.maker = c.apostolicSee)
    (political : c.politicalSociety c.counterparty)
    (entered : c.enteredInto c.agreement c.maker c.counterparty)
    (prior : c.inForceBeforeCode c.agreement) :
    PreservedAgreementByCanon3 c (c.priorTerms c.agreement) :=
  .apostolicAgreement maker political entered prior

theorem qualifying_agreement_has_unchanged_code_outcome
    (c : AgreementCase)
    (maker : c.maker = c.apostolicSee)
    (political : c.politicalSociety c.counterparty)
    (entered : c.enteredInto c.agreement c.maker c.counterparty)
    (prior : c.inForceBeforeCode c.agreement) :
    Canon3Outcome c (unchangedAgreementOutcome c) :=
  ⟨.apostolicAgreement maker political entered prior, rfl⟩

theorem contrary_code_prescript_does_not_defeat_canon3_route
    (c : AgreementCase) (codeVersion : VersionId)
    (maker : c.maker = c.apostolicSee)
    (political : c.politicalSociety c.counterparty)
    (entered : c.enteredInto c.agreement c.maker c.counterparty)
    (prior : c.inForceBeforeCode c.agreement)
    (_contrary : c.contraryCodePrescript codeVersion c.agreement) :
    PreservedAgreementByCanon3 c (c.priorTerms c.agreement) :=
  .apostolicAgreement maker political entered prior

theorem nonapostolic_agreement_has_no_canon3_route
    (c : AgreementCase) (otherMaker : c.maker ≠ c.apostolicSee)
    (terms : String) :
    ¬ PreservedAgreementByCanon3 c terms := by
  intro preserved
  cases preserved with
  | apostolicAgreement maker _ _ _ => exact otherMaker maker

theorem canon3_preservation_does_not_change_terms
    (c : AgreementCase) (terms : String)
    (preserved : PreservedAgreementByCanon3 c terms) :
    terms = c.priorTerms c.agreement := by
  cases preserved
  rfl

theorem preserved_agreement_is_not_abrogated_or_derogated_by_code
    (c : AgreementCase) (outcome : AgreementCodeOutcome)
    (h : Canon3Outcome c outcome) :
    outcome.effect.abrogates = false ∧
      outcome.effect.derogates = false ∧
      outcome.effect.continuesAsBefore = true ∧
      outcome.terms = c.priorTerms c.agreement := by
  rcases h with ⟨_, eq⟩
  rw [eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

end CanonLaw.Stage4.PriorLawContinuity
