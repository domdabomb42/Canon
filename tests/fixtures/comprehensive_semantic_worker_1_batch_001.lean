import CanonLaw.Stage4.AcquiredRightsTransition
import CanonLaw.Stage4.AuthenticInterpretation
import CanonLaw.Stage4.CodeScope
import CanonLaw.Stage4.CodeTransition
import CanonLaw.Stage4.CustomAsInterpreter
import CanonLaw.Stage4.CustomFormation
import CanonLaw.Stage4.CustomRevocation
import CanonLaw.Stage4.DoubtAndIgnorance
import CanonLaw.Stage4.ExpressInvalidity
import CanonLaw.Stage4.GeneralDecreesAndInstructions
import CanonLaw.Stage4.LawInterpretiveMethods
import CanonLaw.Stage4.LawPromulgationAndForce
import CanonLaw.Stage4.LawSuccessionAndReception
import CanonLaw.Stage4.PriorLawContinuity
import CanonLaw.Stage4.SubjectAndRepresentation
import CanonLaw.Stage4.TemporalLawNorms
import CanonLaw.Stage4.TerritorialLawScope

-- CIC:1:main@reconciled
theorem worker1_canon1_scope_boundary : And (CanonLaw.BookI.Canon1.concerns ("Latin" : String) "Latin") (Not (CanonLaw.BookI.Canon1.concerns ("Latin" : String) "Eastern")) := by
  exact And.intro rfl (by unfold CanonLaw.BookI.Canon1.concerns; decide)
#print axioms worker1_canon1_scope_boundary

-- CIC:2:main@reconciled
open CanonLaw.Stage4.PriorLawContinuity in
theorem worker1_canon2_continuity_boundary (c : LiturgicalLawCase) (l : c.liturgical c.law) (p : c.inForceBeforeCode c.law) : And ((Not (c.contraryToCode c.law)) -> ContinuesByCanon2 c) (c.contraryToCode c.law -> Not (ContinuesByCanon2 c)) := by
  exact And.intro (fun nc => ContinuesByCanon2.preserved l p nc) (fun con h => by cases h with | preserved _ _ nc => exact nc con)
#print axioms worker1_canon2_continuity_boundary

-- CIC:3:main@reconciled
open CanonLaw.Stage4.PriorLawContinuity in
theorem worker1_canon3_maker_and_contrary_boundary (c : AgreementCase) (political : c.politicalSociety c.counterparty) (entered : c.enteredInto c.agreement c.maker c.counterparty) (prior : c.inForceBeforeCode c.agreement) : And ((c.maker = c.apostolicSee) -> Canon3Outcome c (unchangedAgreementOutcome c)) (Ne c.maker c.apostolicSee -> Not (PreservedAgreementByCanon3 c (c.priorTerms c.agreement))) := by
  exact And.intro (fun maker => qualifying_agreement_has_unchanged_code_outcome c maker political entered prior) (fun other => nonapostolic_agreement_has_no_canon3_route c other _)
#print axioms worker1_canon3_maker_and_contrary_boundary

-- CIC:4:main@reconciled
open CanonLaw.Stage4.AcquiredRightsTransition CanonLaw.BookI.Canon4 CanonLaw.Ontology in
theorem worker1_canon4_express_revocation_boundary (c : TransitionTitleCase) (v : VersionId) (sel : c.selectedRevocation = some v) (ex : c.expressCodeRevocation v c.title) : And (Not (ProtectedByCanon4 .independentRights c)) (Not (ProtectedByCanon4 .sharedConditions c)) := by
  exact And.intro (express_revocation_blocks_both_readings .independentRights c v sel ex) (express_revocation_blocks_both_readings .sharedConditions c v sel ex)
#print axioms worker1_canon4_express_revocation_boundary

-- CIC:5:p1@reconciled
open CanonLaw.Stage4.CodeTransition in
theorem worker1_canon5p1_reprobated_boundary (c : CustomTransitionCase) (contrary : c.relation = .contrary) (rep : c.expresslyReprobated c.code c.custom) : And (SuppressedByCanon5p1 c) (And (NoRevivalByCanon5p1 c) (Not (TolerableContraryCustomByCanon5p1 c))) := by
  exact And.intro (.reprobated contrary rep) (And.intro (.reprobated contrary rep) (reprobated_custom_cannot_be_tolerated c rep))
#print axioms worker1_canon5p1_reprobated_boundary
open CanonLaw.Stage4.CodeTransition in
theorem worker1_canon5p1_exception_boundary (c : CustomTransitionCase) (noRep : Not (c.expresslyReprobated c.code c.custom)) (excepted : HasExpressExceptionByCanon5p1 c) : Not (SuppressedByCanon5p1 c) := express_exception_prevents_residual_suppression c noRep excepted
#print axioms worker1_canon5p1_exception_boundary

-- CIC:5:p2@reconciled
open CanonLaw.Stage4.CodeTransition in
theorem worker1_canon5p2_relation_boundary (c : CustomTransitionCase) : Iff (PreservedByCanon5p2 c) (c.relation = .beyondLaw) := by
  exact Iff.intro (fun h => by cases h with | beyond rel => exact rel) (fun rel => .beyond rel)
#print axioms worker1_canon5p2_relation_boundary

-- CIC:6:p1@reconciled
open CanonLaw.Stage4.CodeTransition in
theorem worker1_canon6p1_transition_boundary (c : AbrogationCase) (_a : AbrogatedByCanon6p1 c) : c.codeEffectiveAt c.code1983 c.effectiveAt := c.actualTransition
#print axioms worker1_canon6p1_transition_boundary

-- CIC:6:p1i1@reconciled
open CanonLaw.Stage4.CodeTransition in
theorem worker1_canon6p1i1_identity_only (c : AbrogationCase) (kind : c.isCode1917 c.oldLaw) (identity : c.identifiesCode1917 c.oldLaw) (_noContrary : Not (c.contraryToCode c.oldVersion c.code1983)) : AbrogatedByCanon6p1 c := .code1917 kind identity
#print axioms worker1_canon6p1i1_identity_only

-- CIC:6:p1i2@reconciled
open CanonLaw.Stage4.CodeTransition CanonLaw.Ontology in
theorem worker1_canon6p1i2_unselected_exception (c : AbrogationCase) (e : VersionId) (_none : c.exceptionProvision = none) (ex : c.expresslyExceptsParticular e c.oldVersion) : Not (ContraryParticularByCanon6n2 c) := by
  intro route
  exact route.2.2.2 e ex
#print axioms worker1_canon6p1i2_unselected_exception

-- CIC:6:p1i3@reconciled
open CanonLaw.Stage4.CodeTransition in
theorem worker1_canon6p1i3_authority_and_containment (c : AbrogationCase) : And ((Not (c.issuedByApostolicSee c.oldLaw)) -> Not (ApostolicPenalByCanon6n3 c)) (c.containedInCode c.oldVersion c.code1983 -> Not (ApostolicPenalByCanon6n3 c)) := by
  exact And.intro (fun noIssuer h => noIssuer h.2.2.1) (fun contained h => h.2.2.2 contained)
#print axioms worker1_canon6p1i3_authority_and_containment


-- CIC:6:p1i4@reconciled
open CanonLaw.Stage4.CodeTransition in
theorem worker1_canon6p1i4_no_conflict_required (c : AbrogationCase) (u : c.universalLaw c.oldVersion) (d : c.universalDisciplinary c.oldVersion) (full : c.completelyReordersMatter c.code1983 c.oldVersion) (_notContra : Not (c.contraryToCode c.oldVersion c.code1983)) : AbrogatedByCanon6p1 c := .universalDisciplinary u d full
#print axioms worker1_canon6p1i4_no_conflict_required

-- CIC:6:p2@reconciled
open CanonLaw.Stage4.CodeTransition in
theorem worker1_canon6p2_omission_boundary (c : TraditionAssessmentCase) (repeats : c.repeatsFormerLaw c.canon c.formerLaw) (relevant : c.traditionRelevantTo c.canonicalTradition c.formerLaw) (omitted : Not (c.considersTradition c.assessment c.canonicalTradition)) : Not (TraditionDutyByCanon6p2 c) := fun h => omitted (h repeats relevant)
#print axioms worker1_canon6p2_omission_boundary

-- Supplemental c4/c5 clause-specific checks after c6p1i2 defect pattern
open CanonLaw.Stage4.AcquiredRightsTransition CanonLaw.BookI.Canon4 CanonLaw.Ontology in
theorem worker1_canon4_unselected_revocation (c : TransitionTitleCase) (v : VersionId) (_none : c.selectedRevocation = none) (ex : c.expressCodeRevocation v c.title) (r : Reading) : Not (ProtectedByCanon4 r c) := by
  intro h
  exact h.2.2.2.1.2 v ex
#print axioms worker1_canon4_unselected_revocation

open CanonLaw.Stage4.CodeTransition CanonLaw.Ontology in
theorem worker1_canon5p1_unselected_exception (c : CustomTransitionCase) (v : VersionId) (_none : c.selectedException = none) (ex : c.expressCodeException v c.custom) (noRep : Not (c.expresslyReprobated c.code c.custom)) : Not (SuppressedByCanon5p1 c) := by
  exact express_exception_prevents_residual_suppression c noRep (Exists.intro v ex)
#print axioms worker1_canon5p1_unselected_exception


-- CIC:7:main@reconciled
open CanonLaw.Stage4.TemporalLawNorms CanonLaw.Ontology in
theorem worker1_canon7_exact_promulgation (c : PromulgationContext) (v : VersionId) (t : Instant) (event : PromulgatedAt c v t) : EstablishedBy c v t := Exists.intro t (And.intro event (Nat.le_refl _))
#print axioms worker1_canon7_exact_promulgation

-- CIC:8:p1@reconciled
open CanonLaw.Stage4.LawPromulgationAndForce CanonLaw.Ontology in
theorem worker1_canon8p1_no_early_force (c : Canon8Case) (reach : c.reach = .universal) (t : Instant) (early : t.tick < c.promulgatedAt.tick) : Not (InForceByCanon8 c t) := by
  intro h
  cases h with | intro start evidence => exact (Nat.not_le_of_gt early) (Nat.le_trans (universal_force_cannot_precede_promulgation c start reach evidence.1) evidence.2)
#print axioms worker1_canon8p1_no_early_force

-- CIC:8:p2@reconciled
open CanonLaw.Stage4.LawPromulgationAndForce CanonLaw.Ontology in
theorem worker1_canon8p2_aas_determined (c : Canon8Case) (reach : c.reach = .particular) (mode : c.mode = .actaApostolicaeSedis) (determined : c.legislatorDetermined c.version "Acta Apostolicae Sedis") : PromulgatedByCanon8 c := .particularAAS reach mode determined
#print axioms worker1_canon8p2_aas_determined
open CanonLaw.Stage4.LawPromulgationAndForce CanonLaw.Ontology in
theorem worker1_canon8p2_no_early_force (c : Canon8Case) (reach : c.reach = .particular) (t : Instant) (early : t.tick < c.promulgatedAt.tick) : Not (InForceByCanon8 c t) := by
  intro h
  cases h with | intro start evidence => exact (Nat.not_le_of_gt early) (Nat.le_trans (particular_force_cannot_precede_promulgation c start reach evidence.1) evidence.2)
#print axioms worker1_canon8p2_no_early_force

-- CIC:9:main@reconciled
open CanonLaw.Stage4.TemporalLawNorms CanonLaw.Ontology in
theorem worker1_canon9_exact_threshold (s : TemporalScope) : WithinCanon9Scope s s.effectiveFrom := Or.inl (Nat.le_refl _)
#print axioms worker1_canon9_exact_threshold
open CanonLaw.Stage4.TemporalLawNorms CanonLaw.Ontology in
theorem worker1_canon9_express_but_outside (s : TemporalScope) (t : Instant) (_express : s.expresslyRetroactive) (past : t.tick < s.effectiveFrom.tick) (outside : Not (s.retroactiveMatter t)) : Not (WithinCanon9Scope s t) := express_clause_does_not_cover_unstated_past s t past outside
#print axioms worker1_canon9_express_but_outside

-- CIC:10:main@reconciled
open CanonLaw.Stage4.ExpressInvalidity in
theorem worker1_canon10_express_boundary (c : InvalidityClassification) : Iff (ClassifiableByCanon10 c) (Or (c.expresslyMakesActNull c.law c.targetAct) (c.expresslyDisqualifiesPerson c.law c.targetPerson)) := by
  exact Iff.intro (fun h => by cases h with | invalidating n => exact Or.inl n | disqualifying d => exact Or.inr d) (fun h => by cases h with | inl n => exact .invalidating n | inr d => exact .disqualifying d)
#print axioms worker1_canon10_express_boundary

-- CIC:11:main@reconciled
open CanonLaw.Stage4.SubjectAndRepresentation in
theorem worker1_canon11_default_age_boundary (c : EcclesiasticalLawCase) (default : c.expressAgeCondition = none) (complete : c.ageConditionSurveyComplete) : And (Not (Canon11AgeCondition c 6)) (Canon11AgeCondition c 7) := by
  simp [Canon11AgeCondition, default, complete]
#print axioms worker1_canon11_default_age_boundary
open CanonLaw.Stage4.SubjectAndRepresentation in
theorem worker1_canon11_reason_even_with_exception (c : EcclesiasticalLawCase) (noReason : Not (c.effectiveUseOfReason c.person c.ageCase.instant)) : Not (Canon11PersonalScope c) := fun h => noReason h.2.2.1
#print axioms worker1_canon11_reason_even_with_exception

-- CIC:12:p1@reconciled
open CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_canon12p1_subject_boundary (c : TerritorialLawCase) (_universal : c.reach = .universal) (_force : c.inForceAt c.law c.place c.time) (notSubject : Not (c.issuedFor c.law c.person)) : Not (BoundByCanon12p1 c) := fun h => notSubject h.2.1
#print axioms worker1_canon12p1_subject_boundary

-- CIC:12:p2@reconciled
open CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_canon12p2_exemption_excludes_binding (c : TerritorialLawCase) (ex : ExemptByCanon12p2 c) : Not (BoundByCanon12p1 c) := fun b => ex.2 b.2.2
#print axioms worker1_canon12p2_exemption_excludes_binding

-- CIC:12:p3@reconciled
open CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_canon12p3_no_residence (c : TerritorialLawCase) (_subject : c.issuedFor c.law c.person) (noResidence : Not (c.actualResidence c.person c.lawTerritory c.time)) : Not (BoundByCanon12p3 c) := fun h => noResidence h.2.2.2.1
#print axioms worker1_canon12p3_no_residence
open CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_canon12p3_not_issued_for (c : TerritorialLawCase) (noSubject : Not (c.issuedFor c.law c.person)) : Not (BoundByCanon12p3 c) := fun h => noSubject h.2.1
#print axioms worker1_canon12p3_not_issued_for

-- CIC:13:p1@reconciled
open CanonLaw.Stage4.TerritorialLawScope CanonLaw.Ontology in
theorem worker1_canon13p1_unselected_evidence (c : TerritorialLawCase) (v : VersionId) (_none : c.evidentPersonal = none) (id : c.identifiesPersonalException v c.law) : Not (TerritorialPresumptionByCanon13p1 c) := personal_evidence_blocks_territorial_presumption c v id
#print axioms worker1_canon13p1_unselected_evidence

-- CIC:13:p2@reconciled
open CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_canon13p2_route_disjoint (c : TerritorialLawCase) (own : TravelerOwnLawExceptionByCanon13n1 c) (destination : TravelerDestinationLawExceptionByCanon13n2 c) : False := own.2.1 destination.2.1
#print axioms worker1_canon13p2_route_disjoint

-- CIC:13:p2i1@reconciled
open CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_canon13p2i1_third_territory (c : TerritorialLawCase) (_personal : c.personallyDirected c.law) (noHome : Not (c.home.domicile c.person c.lawTerritory c.time)) (noQuasi : Not (c.home.quasiDomicile c.person c.lawTerritory c.time)) : Not (BoundTravelerByCanon13n1 c) := by
  intro h
  cases traveler_own_law_requires_home_in_law_territory c h with | inl d => exact noHome d | inr q => exact noQuasi q
#print axioms worker1_canon13p2i1_third_territory

-- CIC:13:p2i2@reconciled
open CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_canon13p2i2_formality_alone (c : TerritorialLawCase) (reach : c.reach = .particular) (place : c.place = c.lawTerritory) (traveler : TravelerAtDestination c) (formality : c.actFormalities c.law) (_noOrder : Not (c.publicOrder c.law)) (_noImmovable : Not (c.immovableIn c.law c.place)) : TravelerDestinationLawExceptionByCanon13n2 c := And.intro reach (And.intro place (And.intro traveler (Or.inr (Or.inl formality))))
#print axioms worker1_canon13p2i2_formality_alone

-- CIC:13:p3@reconciled
open CanonLaw.Stage4.TerritorialLawScope CanonLaw.Stage4.PersonsAndDomicile in
theorem worker1_canon13p3_no_force (c : TerritorialLawCase) (_transient : transientAt c.home c.person c.time) (noForce : Not (c.inForceAt c.law c.place c.time)) : Not (BoundTransientByCanon13p3 c) := fun h => noForce h.2.1
#print axioms worker1_canon13p3_no_force

-- CIC:14:main@reconciled
open CanonLaw.Stage4.DoubtAndIgnorance CanonLaw.Ontology in
theorem worker1_canon14_reserved_no_usual_grant (c : DoubtCase) (a : SubjectId) (reserved : c.reservedTo = some a) (_fact : c.doubtOfFact c.law c.matter) (noGrant : Not (c.usuallyGrants a c.law c.matter)) : Not (MayDispenseInFactDoubtByCanon14 c) := fun h => noGrant (reserved_fact_doubt_needs_usual_grant c a reserved h)
#print axioms worker1_canon14_reserved_no_usual_grant

-- CIC:15:p1@reconciled
open CanonLaw.Stage4.DoubtAndIgnorance CanonLaw.Ontology in
theorem worker1_canon15p1_unselected_exception (c : InvalidityIgnoranceCase) (v : VersionId) (_none : c.ignorance.expressKnowledgeException = none) (ex : c.ignorance.expresslyMakesKnowledgeRelevant v c.ignorance.law) : Not (EffectUnaffectedByIgnoranceByCanon15p1 c) := express_knowledge_exception_blocks_canon15p1_default c v ex
#print axioms worker1_canon15p1_unselected_exception
open CanonLaw.Stage4.DoubtAndIgnorance in
theorem worker1_canon15p1_factual_object (c : InvalidityIgnoranceCase) (fact : c.ignorance.object = .ownFact) : Not (EffectUnaffectedByIgnoranceByCanon15p1 c) := by
  intro h
  have bad := h.1
  rw [fact] at bad
  cases bad
#print axioms worker1_canon15p1_factual_object

-- CIC:15:p2@reconciled
open CanonLaw.Stage4.DoubtAndIgnorance in
theorem worker1_canon15p2_nonnotorious (c : IgnoranceCase) (obj : c.object = .nonnotoriousOtherFact) (noContrary : Not (c.contraryKnowledgeProved c.law c.person c.object)) : PresumedIgnoranceOrErrorByCanon15p2 c := And.intro obj noContrary
#print axioms worker1_canon15p2_nonnotorious
open CanonLaw.Stage4.DoubtAndIgnorance in
theorem worker1_canon15p2_notorious (c : IgnoranceCase) (obj : c.object = .notoriousOtherFact) : Not (PresumedIgnoranceOrErrorByCanon15p2 c) := by
  intro h
  have bad := h.1
  rw [obj] at bad
  cases bad
#print axioms worker1_canon15p2_notorious

-- CIC:16:p1@reconciled
open CanonLaw.Stage4.AuthenticInterpretation in
theorem worker1_canon16p1_no_grant (c : AuthenticInterpretationCase) (notLegislator : Not (c.legislatorOf c.issuer c.law)) (noEntrustment : forall a, c.legislatorOf a c.law -> Not (c.entrustedBy a c.issuer c.law)) : Not (AuthenticByCanon16p1 c) := interpreter_without_legislative_or_entrusted_power_is_not_authentic c notLegislator noEntrustment
#print axioms worker1_canon16p1_no_grant

-- CIC:16:p2@reconciled
open CanonLaw.Stage4.AuthenticInterpretation CanonLaw.Stage4.TemporalLawNorms CanonLaw.Ontology in
theorem worker1_canon16p2_duty_before_performance (c : AuthenticInterpretationCase) (v : VersionId) (form : ActId -> VersionId -> Prop) (auth : AuthenticByCanon16p1 c) (issued : form c.interpretation v) (ctx : PromulgationContext) (t : Instant) (_notPromulgated : Not (PromulgatedAt ctx v t)) : MustPromulgateLawFormInterpretationByCanon16p2 c v form := authentic_law_form_requires_promulgation c v form auth issued
#print axioms worker1_canon16p2_duty_before_performance
open CanonLaw.Stage4.AuthenticInterpretation CanonLaw.Ontology in
theorem worker1_canon16p2_extension_not_retroactive (c : LawFormInterpretation) (extension : c.kind = .extends) (t : Instant) (earlier : t.tick < c.promulgatedAt.tick) : Not (InterpretationAppliesByCanon16p2 c t) := by
  intro h
  cases h.2.2 with | inl certain => rw [extension] at certain; cases certain | inr after => exact (Nat.not_le_of_gt earlier) after.1
#print axioms worker1_canon16p2_extension_not_retroactive

-- CIC:16:p3@reconciled
open CanonLaw.Stage4.AuthenticInterpretation CanonLaw.Ontology in
theorem worker1_canon16p3_multiple_parties (c : ParticularInterpretation) (p q : SubjectId) (m : String) (_different : Ne p q) (competent : c.competentForParticularAct c.base.issuer c.form c.base.interpretation) (_notAuthentic : Not (AuthenticByCanon16p1 c.base)) (ap : c.addressedTo c.base.interpretation p) (aq : c.addressedTo c.base.interpretation q) (matter : c.concernsMatter c.base.interpretation m) : And (BindsByCanon16p3 c p m) (BindsByCanon16p3 c q m) := And.intro (competent_particular_interpretation_binds_addressed_scope c p m competent ap matter) (competent_particular_interpretation_binds_addressed_scope c q m competent aq matter)
#print axioms worker1_canon16p3_multiple_parties
open CanonLaw.Stage4.AuthenticInterpretation CanonLaw.Ontology in
theorem worker1_canon16p3_unrelated_matter (c : ParticularInterpretation) (p : SubjectId) (m : String) (unrelated : Not (c.concernsMatter c.base.interpretation m)) : Not (BindsByCanon16p3 c p m) := particular_interpretation_cannot_affect_unaddressed_matter c p m unrelated
#print axioms worker1_canon16p3_unrelated_matter

-- CIC:17:main@reconciled
open CanonLaw.Stage4.LawInterpretiveMethods in
theorem worker1_canon17_no_parallel_still_purpose (c : Canon17Case) (_none : c.parallelPlaces = []) (doubt : c.doubtfulAndObscure c.law c.reading) (noPurpose : Not (c.consideredPurpose c.reading c.law)) : Not (InterpretedByCanon17 c) := fun h => noPurpose (h.2 doubt).2.1
#print axioms worker1_canon17_no_parallel_still_purpose

-- CIC:18:main@reconciled
open CanonLaw.Stage4.LawInterpretiveMethods in
theorem worker1_canon18_exception_alone (c : Canon18Case) (ex : c.exceptionFromLaw c.law) (_notPenal : Not (c.penal c.law)) (_notRestriction : Not (c.restrictsFreeExerciseOfRights c.law)) : StrictByCanon18 c := .legalException ex
#print axioms worker1_canon18_exception_alone

-- CIC:19:main@reconciled
open CanonLaw.Stage4.LawInterpretiveMethods CanonLaw.Ontology in
theorem worker1_canon19_relevant_omission (c : LacunaCase) (v : VersionId) (relevant : c.relevantSimilarLaw v c.matter) (omitted : Not (c.consideredSimilarLaw c.proposedResolution v)) : Not (ResolutionMethodByCanon19 c) := omitted_relevant_similar_law_violates_canon19_method c v relevant omitted
#print axioms worker1_canon19_relevant_omission
open CanonLaw.Stage4.LawInterpretiveMethods in
theorem worker1_canon19_empty_similar_list (c : LacunaCase) (_empty : c.similarLaws = []) (penal : c.penal c.matter) : Not (ResolutionMethodByCanon19 c) := penal_case_cannot_use_canon19_lacuna_route c penal
#print axioms worker1_canon19_empty_similar_list

-- CIC:20:main@reconciled
open CanonLaw.Stage4.LawSuccessionAndReception in
theorem worker1_canon20_express_even_summary_absent (c : LawSuccessionCase) (_universal : c.laterReach = .universal) (_particular : c.earlierParticular c.earlier) (_unmentioned : Not (c.expresslyTouchesProtectedLaw c.later c.earlier)) (express : c.expresslyDisplaces c.later c.earlier c.affectedExtent) (effective : c.currentlyEffective c.later c.operativeAt) (ordered : c.laterPromulgated.tick ≤ c.operativeAt.tick) : DisplacedByCanon20 c := express_displacement_defeats_protection c express effective ordered
#print axioms worker1_canon20_express_even_summary_absent

-- CIC:21:main@reconciled
open CanonLaw.Stage4.LawSuccessionAndReception in
theorem worker1_canon21_nonpresumption_in_doubt (c : RevocationDoubtCase) (doubt : c.doubtfulRevocation c.later c.earlier) : And (DispositionByCanon21 c .doNotPresumeRevoked) (Not (DispositionCompliesByCanon21 c .presumeRevoked)) := And.intro (.noPresumption doubt) (presuming_revocation_in_doubt_violates_canon21 c doubt)
#print axioms worker1_canon21_nonpresumption_in_doubt
open CanonLaw.Stage4.LawSuccessionAndReception in
theorem worker1_canon21_nondoubt_no_constraint (c : RevocationDoubtCase) (noDoubt : Not (c.doubtfulRevocation c.later c.earlier)) (d : DoubtDisposition) : DispositionCompliesByCanon21 c d := fun doubt => False.elim (noDoubt doubt)
#print axioms worker1_canon21_nondoubt_no_constraint

-- CIC:22:main@reconciled
open CanonLaw.Stage4.LawSuccessionAndReception CanonLaw.Ontology in
theorem worker1_canon22_unselected_exception (c : CivilReceptionCase) (e : CivilEffectId) (v : VersionId) (_none : c.contraryCanonicalProvision = none) (ex : c.canonProvidesOtherwise v c.matter e) : Not (SameEffectInCanonLawByCanon22 c e) := any_canonical_exception_blocks_civil_effect c e v ex
#print axioms worker1_canon22_unselected_exception
open CanonLaw.Stage4.LawSuccessionAndReception in
theorem worker1_canon22_wrong_matter (c : CivilReceptionCase) (e : CivilEffectId) (noEffectHere : Not (c.civilEffect c.civilLaw c.matter e)) : Not (SameEffectInCanonLawByCanon22 c e) := fun h => noEffectHere h.2.1
#print axioms worker1_canon22_wrong_matter

-- CIC:23:main@reconciled
open CanonLaw.Stage4.CustomFormation in
theorem worker1_canon23_approved_but_not_introduced (c : FormationCase) (_approval : ApprovedByCanon23 c) (noIntroduction : Not (c.introducedByFaithful c.custom c.community)) : Not (QualifiedCustomByCanons23to26 c) := fun h => noIntroduction h.1.1
#print axioms worker1_canon23_approved_but_not_introduced

-- CIC:24:p1@reconciled
open CanonLaw.Stage4.CustomFormation in
theorem worker1_canon24p1_conflict_despite_approval (c : FormationCase) (_approved : ApprovedByCanon23 c) (_ancient : c.centenary c.custom) (conflict : c.contraryToDivineLaw c.custom) : Not (QualifiedCustomByCanons23to26 c) := divine_law_conflict_blocks_custom_force c conflict
#print axioms worker1_canon24p1_conflict_despite_approval

-- CIC:24:p2@reconciled
open CanonLaw.Stage4.CustomFormation CanonLaw.Ontology in
theorem worker1_canon24p2_other_applicable_law (c : FormationCase) (v : VersionId) (_notSelected : Ne v c.law) (beyond : c.relation = .beyondLaw) (rep : c.expresslyReprobated v c.custom) : Not (QualifiedCustomByCanons23to26 c) := by
  apply any_express_reprobation_blocks_nonconforming_custom_force c v _ rep
  intro conforming
  rw [beyond] at conforming
  cases conforming
#print axioms worker1_canon24p2_other_applicable_law

-- CIC:25:main@reconciled
open CanonLaw.Stage4.CustomFormation CanonLaw.Ontology in
theorem worker1_canon25_intent_wrong_period (c : FormationCase) (other : Interval) (_different : Ne other c.observation) (_intentOther : c.intendsToIntroduceLaw c.community c.custom other) (noIntentHere : Not (c.intendsToIntroduceLaw c.community c.custom c.observation)) : Not (QualifiedCustomByCanons23to26 c) := custom_without_legal_intent_lacks_canon25_force c noIntentHere
#print axioms worker1_canon25_intent_wrong_period

-- CIC:26:main@reconciled
open CanonLaw.Stage4.CustomFormation in
theorem worker1_canon26_duration_without_legitimacy (c : FormationCase) (_elapsed : ThirtyContinuousCompleteYears c) (noApproval : Not (SpecificApprovalByCanon26 c)) (notLegitimate : Not (c.legitimatelyObserved c.custom c.community c.observation)) : Not (DurationOrApprovalByCanon26 c) := unlawful_observation_without_approval_lacks_canon26_route c noApproval notLegitimate
#print axioms worker1_canon26_duration_without_legitimacy
open CanonLaw.Stage4.CustomFormation in
theorem worker1_canon26_beyond_not_ancient (c : FormationCase) (beyond : c.relation = .beyondLaw) (_prohibited : c.prohibitsFutureCustoms c.law) (_notCentenary : Not (c.centenary c.custom)) (_notImmemorial : Not (c.immemorial c.custom)) : FutureCustomAllowedByCanon26 c := beyond_law_custom_does_not_need_ancient_prohibition_exception c beyond
#print axioms worker1_canon26_beyond_not_ancient
open CanonLaw.Stage4.CustomFormation in
theorem worker1_canon26_contrary_prohibition (c : FormationCase) (contrary : c.relation = .contrary) (prohibited : c.prohibitsFutureCustoms c.law) (qualified : QualifiedCustomByCanons23to26 c) : Or (c.centenary c.custom) (c.immemorial c.custom) := prohibitory_clause_requires_ancient_custom c prohibited qualified contrary
#print axioms worker1_canon26_contrary_prohibition

-- supplemental c23 shared c26 legitimacy fix
open CanonLaw.Stage4.CustomFormation in
theorem worker1_canon23_unlawful_observation_no_approval (c : FormationCase) (noSpecific : Not (LegislatorApprovalByCanon23 c)) (notLegitimate : Not (c.legitimatelyObserved c.custom c.community c.observation)) : Not (ApprovedByCanon23 c) := by
  intro approval
  cases approval with
  | inl specific => exact noSpecific specific
  | inr elapsed => exact notLegitimate elapsed.2.2
#print axioms worker1_canon23_unlawful_observation_no_approval

-- CIC:27:main@reconciled
open CanonLaw.Stage4.CustomAsInterpreter CanonLaw.Stage4.CustomFormation in
theorem worker1_canon27_evidentiary_boundary (c : CustomInterpretationCase) (evidence : c.selection = .evidentiary) (qualified : QualifiedCustomByCanons23to26 c.custom) : And (MustConsiderCustomByCanon27 c) (Not (PreferCustomReadingByCanon27 c)) := evidentiary_reading_requires_consideration_without_preference c evidence qualified
#print axioms worker1_canon27_evidentiary_boundary

-- CIC:28:main@reconciled
open CanonLaw.Stage4.CustomRevocation in
theorem worker1_canon28_unoperative_revokers (c : CustomRevocationCase) (_contraryCustom : c.contraryCustom c.laterCustom c.target) (_contraryLaw : c.contraryLaw c.laterLaw c.target) (noC : Not (c.laterCustomInForce c.laterCustom c.operativeAt)) (noL : Not (c.laterLawInForce c.laterLaw c.operativeAt)) : Not (RevokedByCanon28 c) := custom_or_law_without_force_cannot_revoke c noC noL
#print axioms worker1_canon28_unoperative_revokers

-- CIC:29:main@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon29_other_act_competence (c : LegislativeDecreeCase) (a : ActId) (_other : Ne a c.decree.id) (_power : c.legislatorFor c.issuer c.community a) (noPower : Not (c.legislatorFor c.issuer c.community c.decree.id)) (noExecutive : Not (c.hasOnlyExecutivePower c.issuer)) : Not (LawProperByCanon29 c) := by
  intro law
  cases law.2 with | legislator granted _ => exact noPower granted | expressExecutiveGrant _ _ executive _ _ _ _ _ => exact noExecutive executive
#print axioms worker1_canon29_other_act_competence

-- CIC:30:main@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon30_valid_unselected_grant (c : LegislativeDecreeCase) (v : VersionId) (a : SubjectId) (executive : c.hasOnlyExecutivePower c.issuer) (_none : c.legislativeGrant = none) (issued : c.grantIssuedBy v a) (competent : c.legislatorFor a c.community c.decree.id) (ex : c.expresslyGrantsInParticularCase v c.issuer c.decree.id) (lawful : c.grantAccordingToLaw v c.decree.id) (conditions : c.conditionsInGrantObserved v c.decree.id) : AuthorizedToIssueByCanons29and30 c := .expressExecutiveGrant v a executive issued competent ex lawful conditions
#print axioms worker1_canon30_valid_unselected_grant
open CanonLaw.Stage4.GeneralDecreesAndInstructions in
theorem worker1_canon30_incompetent_grantor (c : LegislativeDecreeCase) (exec : c.hasOnlyExecutivePower c.issuer) (noCompetent : forall a, Not (c.legislatorFor a c.community c.decree.id)) : Not (LawProperByCanon29 c) := by
  intro law
  cases law.2 with | legislator _ noExec => exact noExec exec | expressExecutiveGrant _ a _ _ competent _ _ _ => exact noCompetent a competent
#print axioms worker1_canon30_incompetent_grantor

-- CIC:31:p1@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions in
theorem worker1_canon31p1_proposal_no_performance_required (c : ExecutoryDecreeAuthorization) (power : c.executivePower c.issuer) (competent : c.withinCompetence c.issuer c.decree) (urges : c.urgesCompliance c.decree c.law) : MayIssueExecutoryDecreeByCanon31p1 c := And.intro power (And.intro competent (Or.inr urges))
#print axioms worker1_canon31p1_proposal_no_performance_required
open CanonLaw.Stage4.GeneralDecreesAndInstructions in
theorem worker1_canon31p1_proposal_outside (c : ExecutoryDecreeAuthorization) (outside : Not (c.withinCompetence c.issuer c.decree)) : Not (MayIssueExecutoryDecreeByCanon31p1 c) := fun h => outside h.2.1
#print axioms worker1_canon31p1_proposal_outside

-- CIC:31:p2@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon31p2_duty_before_publication (c : ExecutoryDecreeAuthorization) (issued published : ActId -> Prop) (permission : MayIssueExecutoryDecreeByCanon31p1 c) (actualIssue : issued c.decree) (_notPublished : Not (published c.decree)) : MustFollowCanon8ByCanon31p2 c issued := issued_executory_decree_requires_canon8 c issued permission actualIssue
#print axioms worker1_canon31p2_duty_before_publication

-- CIC:32:main@reconciled
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon32_prior_subject_scope (c : ExecutoryDecreeCase) (p : SubjectId) (earlier later : Instant) (_old : c.bindsUnderLaw c.law p earlier) (noLater : Not (c.bindsUnderLaw c.law p later)) : Not (ObligedByCanon32 c p later) := decree_binds_only_person_bound_by_parent_law c p later noLater
#print axioms worker1_canon32_prior_subject_scope
open CanonLaw.Stage4.GeneralDecreesAndInstructions CanonLaw.Ontology in
theorem worker1_canon32_nonoperative (c : ExecutoryDecreeCase) (p : SubjectId) (t : Instant) (_parentBinds : c.bindsUnderLaw c.law p t) (nonoperative : Not (c.decreeOperativeAt c.decree.id t)) : Not (ObligedByCanon32 c p t) := nonoperative_decree_does_not_bind_by_canon32 c p t nonoperative
#print axioms worker1_canon32_nonoperative
