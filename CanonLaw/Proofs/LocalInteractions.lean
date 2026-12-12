import CanonLaw.BookI.Canon4
import CanonLaw.BookI.Canon6
import CanonLaw.BookI.Canon82
import CanonLaw.BookI.Canon115
import CanonLaw.BookI.Canon120
import CanonLaw.BookI.Canon124
import CanonLaw.BookI.Canon125
import CanonLaw.BookI.Canon126
import CanonLaw.BookI.Canon127
import CanonLaw.BookI.Canon135
import CanonLaw.BookI.Canon142
import CanonLaw.BookI.Canon144
import CanonLaw.BookI.Canon149
import CanonLaw.BookI.Canon150
import CanonLaw.BookI.Canon181
import CanonLaw.BookII.Canon265
import CanonLaw.BookII.Canon267
import CanonLaw.BookII.Canon285
import CanonLaw.BookII.Canon286
import CanonLaw.BookII.Canon288
import CanonLaw.BookII.Canon306
import CanonLaw.BookII.Canon308
import CanonLaw.BookII.Canon322
import CanonLaw.Core.LocalJudgments

namespace CanonLaw.LocalInteractions

open CanonLaw.BookI CanonLaw.BookII

/-- Repeal of a general prior law and preservation of a particular title are
    logically compatible: the object of the two rules is different. -/
theorem repeal_compatible_with_title (r : Canon4.Reading) (f : Canon4.Facts)
    (h : Canon4.isProtected r f) :
    Canon6.abrogates1917 true true = true ∧
    Canon4.Complies r f (some f.title) := by
  exact ⟨rfl, fun _ => rfl⟩

/-- Failure of the initial three-member threshold does not establish extinction
    of a formerly constituted person with a single survivor. -/
theorem formation_threshold_not_survival_threshold :
    Canon115.aggregateSizeGate 1 = false ∧
    Canon120.lastMemberExercise 1 true true = true ∧
    Canon120.extinctionGround false 0 false false false = false := by decide

/-- External correctness may produce a presumption even if a separately
    established substantial error defeats actual validity. -/
theorem presumption_and_rebuttal_can_coexist :
    Canon124.validityPresumption true = true ∧
    Canon126.invalidityGround true true = true := by decide

/-- Mere disagreement after consultation is not the failure to hear counsel;
    lack of required consent is a different ground of invalidity. -/
theorem consent_and_counsel_not_interchangeable :
    Canon127.individualConsentInvalidity true true false = true ∧
    Canon127.individualCounselInvalidity true true = false := by decide

/-- A previously delegated power can cease while the limited internal-forum
    inadvertent-lapse exception still applies to a particular act. -/
theorem expiry_and_internal_exception :
    Canon142.delegationCessation false true false false false false false false = true ∧
    Canon142.inadvertentInternalValidity true true true = true := by decide

/-- Exact two-thirds count: one missing vote can decide the threshold. -/
theorem postulation_boundary :
    Canon181.twoThirdsGate 20 30 = true ∧
    Canon181.twoThirdsGate 19 30 = false := by decide

/-- Canon 288 defeats the listed default prohibitions for a permanent deacon
    in the absence of particular law to the contrary. -/
theorem permanent_deacon_exception (business permission civilPower : Bool) :
    Canon286.businessBar true business permission (Canon288.listedRulesBind true false) = false ∧
    Canon285.civilOfficeBar true civilPower (Canon288.listedRulesBind true false) = false := by
  cases business <;> cases permission <;> cases civilPower <;> decide

/-- Membership benefits and the bar on unlawful dismissal coexist. A purported
    dismissal must be classified as legitimate before benefits are lost. -/
theorem association_unlawful_dismissal_model :
    Canon308.dismissalBar true false true = true ∧
    Canon306.associationBenefits true false = true := by decide

/-- An express decree alone cannot establish private-association personality
    where statute approval is absent. -/
theorem private_personality_missing_approval :
    Canon322.personalityAcquisitionGate true true false = false := by decide

end CanonLaw.LocalInteractions
