import CanonLaw.Stage4.LawPromulgationAndForce
import CanonLaw.Stage4.TimeComputation
import CanonLaw.Versions.Generated

/-! Conditional pathways only, for the separate 1998 c1371 n1 candidate.
No authoritative classification or concrete law-in-force result is asserted. -/
namespace ComprehensiveSemantic.Worker3.EffectiveDate1998
open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce

-- Two source-relative routes: supplied immediate-by-nature classification makes
-- promulgation the start, while the ordinary route awaits the supplied endpoint.
example (c : Canon8Case) (scope : c.version.key = "CIC:1371:whole:ad_tuendam_fidem_1998")
    (universal : c.reach = .universal) (mode : c.mode = .actaApostolicaeSedis)
    (immediate : c.natureImmediatelyBinds c.version) (probe : Instant)
    (between : c.promulgatedAt.tick <= probe.tick) : InForceByCanon8 c probe :=
  let _ := scope
  ⟨c.promulgatedAt,.universalImmediate (.universalAAS universal mode) universal immediate,between⟩

example (c : Canon8Case) (scope : c.version.key = "CIC:1371:whole:ad_tuendam_fidem_1998")
    (universal : c.reach = .universal) (mode : c.mode = .actaApostolicaeSedis)
    (notImmediate : ¬ c.natureImmediatelyBinds c.version) (survey : c.specialTermSurveyComplete)
    (noSpecial : c.specialTerm = none) (probe : Instant)
    (early : probe.tick < (c.threeMonthsAfter c.universalBaseDate).tick) : ¬ InForceByCanon8 c probe := by
  intro active
  obtain ⟨start,began,elapsed⟩ := active
  cases began with
  | universalImmediate _ _ immediate => exact notImmediate immediate
  | universalSpecial _ _ _ someTerm _ => rw [noSpecial] at someTerm; contradiction
  | universalDefault _ _ _ _ _ => omega
  | particularSpecial _ _ particular _ _ => rw [universal] at particular; contradiction
  | particularDefault _ particular _ _ => rw [universal] at particular; contradiction

example (c : Canon8Case) (scope : c.version.key = "CIC:1371:whole:ad_tuendam_fidem_1998")
    (universal : c.reach = .universal) (mode : c.mode = .actaApostolicaeSedis)
    (notImmediate : ¬ c.natureImmediatelyBinds c.version) (survey : c.specialTermSurveyComplete)
    (noSpecial : c.specialTerm = none) : InForceByCanon8 c (c.threeMonthsAfter c.universalBaseDate) :=
  let _ := scope
  ⟨_,.universalDefault (.universalAAS universal mode) universal notImmediate survey noSpecial,Nat.le_refl _⟩

-- Date model separates the start-of-day exception and completed final day.
open CanonLaw.Stage4.TimeComputation in
example : countInitialDay false false = false := rfl
open CanonLaw.Stage4.TimeComputation in
example : countInitialDay true false = true := rfl
open CanonLaw.Stage4.TimeComputation in
example : countFinalDay false = true := rfl

-- The generated version registry deliberately abstains, even if a query is
-- after either hypothetical 1998 endpoint.
example (day : Nat) : CanonLaw.Versions.select CanonLaw.VersionData.history "CIC:1371:whole:all" day = none :=
  CanonLaw.Versions.unknown_date_abstains _ _ _ (by decide)

end ComprehensiveSemantic.Worker3.EffectiveDate1998
