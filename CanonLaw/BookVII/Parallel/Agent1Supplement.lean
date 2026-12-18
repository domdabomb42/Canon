import CanonLaw.BookVII.Canon1572
import CanonLaw.BookVII.Canon1622

namespace CanonLaw.BookVII.Parallel.Agent1Supplement

/-- c. 1572, item 4: a testimony evaluation must account for both co-witnesses
and corroboration by other elements of proof. These are classified case facts,
not a verdict on credibility or evidentiary sufficiency. -/
structure CorroborationReview where
  testimonyIsBeingEvaluated : Bool
  coWitnessesExist : Bool
  otherProofConfirms : Bool
  corroborationFactorsConsidered : Bool
  deriving DecidableEq, Repr

def canon1572Item4ReviewComplies (r : CorroborationReview) : Bool :=
  (!r.testimonyIsBeingEvaluated) || r.corroborationFactorsConsidered

def canon1572Item4EvaluationOmission (r : CorroborationReview) : Bool :=
  r.testimonyIsBeingEvaluated && !r.corroborationFactorsConsidered

theorem canon1572Item4_compliance_iff_no_evaluation_or_factor_considered
    (r : CorroborationReview) :
    Iff (canon1572Item4ReviewComplies r = true)
      (Or (r.testimonyIsBeingEvaluated = false) (r.corroborationFactorsConsidered = true)) := by
  cases r with
  | mk evaluating coWitnessesExist otherProofConfirms considered =>
      cases evaluating <;> cases coWitnessesExist <;> cases otherProofConfirms <;> cases considered <;> decide

theorem canon1572Item4_omitted_factors_fail_review (r : CorroborationReview)
    (evaluated : r.testimonyIsBeingEvaluated = true)
    (omitted : r.corroborationFactorsConsidered = false) :
    canon1572Item4ReviewComplies r = false := by
  cases r <;> simp_all [canon1572Item4ReviewComplies]

theorem canon1572Item4_no_evaluation_has_no_omission (r : CorroborationReview)
    (notEvaluated : r.testimonyIsBeingEvaluated = false) :
    canon1572Item4EvaluationOmission r = false := by
  cases r <;> simp_all [canon1572Item4EvaluationOmission]

/-- c. 1622, item 6: only the conjunction of a judgment against a party and
that party's classified legitimate absence under c. 1593 §2 establishes this
listed remediable nullity ground. -/
def canon1622Item6NullityGround
    (sentenceAgainstParty : Bool)
    (partyLegitimatelyAbsent1593p2 : Bool) : Bool :=
  sentenceAgainstParty && partyLegitimatelyAbsent1593p2

theorem canon1622Item6_ground_requires_both_facts
    (sentenceAgainstParty partyLegitimatelyAbsent1593p2 : Bool)
    (ground : canon1622Item6NullityGround sentenceAgainstParty partyLegitimatelyAbsent1593p2 = true) :
    sentenceAgainstParty = true ∧ partyLegitimatelyAbsent1593p2 = true := by
  cases sentenceAgainstParty <;> cases partyLegitimatelyAbsent1593p2 <;> simp [canon1622Item6NullityGround] at ground ⊢

theorem canon1622Item6_no_sentence_against_party_no_ground
    (partyLegitimatelyAbsent1593p2 : Bool) :
    canon1622Item6NullityGround false partyLegitimatelyAbsent1593p2 = false := by
  cases partyLegitimatelyAbsent1593p2 <;> rfl

theorem canon1622Item6_no_legitimate_absence_no_ground
    (sentenceAgainstParty : Bool) :
    canon1622Item6NullityGround sentenceAgainstParty false = false := by
  cases sentenceAgainstParty <;> rfl

end CanonLaw.BookVII.Parallel.Agent1Supplement
