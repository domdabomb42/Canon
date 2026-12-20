import CanonLaw.Stage4.ExecutivePrescriptObservance
import CanonLaw.Stage4.OrdinaryPowerContinuity
import CanonLaw.Stage4.LawPromulgationAndForce
import CanonLaw.Stage4.LawSuccessionAndReception
import CanonLaw.Stage4.TemporalLawNorms
import CanonLaw.Stage4.ExpressInvalidity
import CanonLaw.Stage4.SubjectAndRepresentation
import CanonLaw.Stage4.TerritorialLawScope
import CanonLaw.Stage4.DoubtAndIgnorance
import CanonLaw.Stage4.AuthenticInterpretation
import CanonLaw.Stage4.LawInterpretiveMethods
import CanonLaw.Stage4.JuridicPatrimony
import CanonLaw.Stage4.JuridicContinuance
import CanonLaw.Stage4.CollegialVoting
import CanonLaw.Stage4.RequiredConsultation
import CanonLaw.Stage4.DispensationCompetence
import CanonLaw.Stage4.CodeTransition
import CanonLaw.Stage4.CustomAsInterpreter

open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c8_known_term_not_none (c : Canon8Case) t
    (known : c.expresslySetsSpecialTerm c.version t) : c.specialTerm = some t :=
  (c.specialTermCoherent t).mpr known
#print axioms worker1_legacy_c8_known_term_not_none

open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c8_unresolved_conflict_no_start (c : Canon8Case) t term
    (reach : c.reach = .universal) (nature : c.natureImmediatelyBinds c.version)
    (known : c.specialTerm = some term) (unresolved : c.immediateSpecialConflictResolution = none) :
    ¬ ForceBeginsByCanon8 c t := by
  intro h
  cases h with
  | universalImmediate _ _ _ _ priority =>
    rcases priority with silent | chosen
    · rw [known] at silent
      cases silent
    · rw [unresolved] at chosen
      cases chosen
  | universalSpecial _ _ _ _ _ _ priority =>
    rcases priority with notNature | chosen
    · exact notNature nature
    · rw [unresolved] at chosen
      cases chosen
  | universalDefault _ _ notNature _ _ => exact notNature nature
  | particularSpecial _ _ particular _ _ _ =>
    rw [reach] at particular
    cases particular
  | particularDefault _ particular _ _ =>
    rw [reach] at particular
    cases particular
#print axioms worker1_legacy_c8_unresolved_conflict_no_start

open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c8_resolved_express_term (c : Canon8Case) t
    (published : PromulgatedByCanon8 c) (reach : c.reach = .universal)
    (selected : c.specialTerm = some t) (ordered : c.promulgatedAt.tick ≤ t.tick)
    (choice : c.immediateSpecialConflictResolution = some .expressTermPriority) :
    ForceBeginsByCanon8 c t :=
  .universalSpecial t published reach selected ((c.specialTermCoherent t).mp selected)
    ordered (Or.inr choice)
#print axioms worker1_legacy_c8_resolved_express_term

open CanonLaw.Ontology CanonLaw.Stage4.TemporalLawNorms in
theorem worker1_legacy_c9_matter_specific_scope (s : TemporalScope) t
    (past : t.tick < s.effectiveFrom.tick) (express : s.expresslyRetroactive)
    (applies : s.retroactiveMatterFor s.version s.matter t)
    (other : String) (_distinct : other ≠ s.matter)
    (outside : ¬ s.retroactiveMatterFor s.version other t) :
    WithinCanon9Scope s t ∧ ¬ WithinCanon9Scope {s with matter := other} t := by
  constructor
  · exact Or.inr ⟨express, applies⟩
  · exact express_clause_does_not_cover_unstated_past {s with matter := other} t past outside
#print axioms worker1_legacy_c9_matter_specific_scope

open CanonLaw.Ontology CanonLaw.Stage4.ExpressInvalidity in
theorem worker1_legacy_c10_juridic_person_disqualification (c : InvalidityClassification)
    j (target : c.targetPerson = .juridic j)
    (express : c.expresslyDisqualifiesPerson c.law (.juridic j)) :
    ClassifiableByCanon10 c := by
  apply ClassifiableByCanon10.disqualifying
  rw [target]
  exact express
#print axioms worker1_legacy_c10_juridic_person_disqualification

open CanonLaw.Stage4.SubjectAndRepresentation in
theorem worker1_legacy_c11_known_exception_no_default (c : EcclesiasticalLawCase) condition
    (known : c.expresslySetsAgeCondition c.version condition) :
    c.expressAgeCondition = some condition :=
  (c.ageConditionSummaryCoherent condition).mpr known
#print axioms worker1_legacy_c11_known_exception_no_default

open CanonLaw.Stage4.SubjectAndRepresentation in
theorem worker1_legacy_c11_unreviewed_default_no_age (c : EcclesiasticalLawCase)
    (default : c.expressAgeCondition = none) (incomplete : ¬ c.ageConditionSurveyComplete) :
    ¬ Canon11AgeCondition c 7 := by
  intro eligible
  exact incomplete (by simpa [Canon11AgeCondition, default] using eligible)
#print axioms worker1_legacy_c11_unreviewed_default_no_age

open CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_legacy_c13_nonselected_personal_witness (c : TerritorialLawCase)
    w (_none : c.evidentPersonal = none) (identifies : c.identifiesPersonalException w c.law) :
    c.personallyDirected c.law ∧ ¬ TerritorialPresumptionByCanon13p1 c :=
  ⟨c.evidenceEstablishesPersonal w identifies, personal_evidence_blocks_territorial_presumption c w identifies⟩
#print axioms worker1_legacy_c13_nonselected_personal_witness

open CanonLaw.Stage4.TerritorialLawScope in
theorem worker1_legacy_c13_harm_from_transgression (c : TerritorialLawCase)
    (result : TravelerOwnLawExceptionByCanon13n1 c)
    (notPersonal : ¬ c.personallyDirected c.law) :
    c.transgressionPrejudicesTerritory c.law c.person c.lawTerritory c.time := by
  rcases result.2.2.2.2 with harm | personal
  · exact harm
  · exact False.elim (notPersonal personal)
#print axioms worker1_legacy_c13_harm_from_transgression

open CanonLaw.Stage4.DoubtAndIgnorance in
theorem worker1_legacy_c14_no_reservation_summary_loophole (c : DoubtCase) a
    (reserved : c.actualReservation a c.law c.matter) (absent : c.reservedTo = none) : False := by
  have known := (c.reservationSummaryCoherent a).mpr reserved
  rw [absent] at known
  cases known
#print axioms worker1_legacy_c14_no_reservation_summary_loophole

open CanonLaw.Stage4.DoubtAndIgnorance in
theorem worker1_legacy_c14_incomplete_reservation_survey (c : DoubtCase)
    (unknown : ¬ c.reservationSurveyComplete) : ¬ MayDispenseInFactDoubtByCanon14 c :=
  fun may => unknown may.2.1
#print axioms worker1_legacy_c14_incomplete_reservation_survey

open CanonLaw.Ontology CanonLaw.Stage4.AuthenticInterpretation CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c16_no_mature_interpretation (c : LawFormInterpretation) t
    (notCommenced : ¬ InForceByCanon8 c.effectiveCase c.decisionAt) :
    ¬ InterpretationAppliesByCanon16p2 c t :=
  fun applies => notCommenced applies.1.2.2.1
#print axioms worker1_legacy_c16_no_mature_interpretation

open CanonLaw.Ontology CanonLaw.Stage4.AuthenticInterpretation CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c16_not_retroactive_during_vacatio (c : LawFormInterpretation) t
    (notCertain : c.kind ≠ .declaresCertain)
    (notCommenced : ¬ InForceByCanon8 c.effectiveCase t) :
    ¬ InterpretationAppliesByCanon16p2 c t := by
  intro applies
  rcases applies.2.2 with certain | commenced
  · exact notCertain certain
  · exact notCommenced commenced.2
#print axioms worker1_legacy_c16_not_retroactive_during_vacatio

open CanonLaw.Stage4.LawInterpretiveMethods in
theorem worker1_legacy_c17_doubt_and_obscurity (c : Canon17Case)
    (doubt : c.meaningDoubtful c.law c.reading)
    (obscure : c.meaningObscure c.law c.reading)
    (method : InterpretedByCanon17 c) : c.consideredPurpose c.reading c.law :=
  (method.2 (by simp [Canon17Case.doubtfulAndObscure, doubt, obscure])).2.1
#print axioms worker1_legacy_c17_doubt_and_obscurity

open CanonLaw.Stage4.LawInterpretiveMethods in
theorem worker1_legacy_c17_doubt_without_obscurity (c : Canon17Case)
    (_doubt : c.meaningDoubtful c.law c.reading)
    (clear : ¬ c.meaningObscure c.law c.reading) :
    ¬ c.doubtfulAndObscure c.law c.reading :=
  fun h => clear ((show c.meaningDoubtful c.law c.reading ∧ c.meaningObscure c.law c.reading from by
    simpa [Canon17Case.doubtfulAndObscure] using h).2)
#print axioms worker1_legacy_c17_doubt_without_obscurity

open CanonLaw.Stage4.LawInterpretiveMethods in
theorem worker1_legacy_c18_no_penalty_or_right_restriction_or_exception (c : Canon18Case)
    (noPenalty : ¬ c.establishesPenalty c.law)
    (noRestriction : ¬ c.restrictsFreeExerciseOfRights c.law)
    (noException : ¬ c.exceptionFromLaw c.law) : ¬ StrictByCanon18 c := by
  intro h
  cases h with
  | penal penal => exact noPenalty penal
  | restrictedRights rights => exact noRestriction rights
  | legalException exception => exact noException exception
#print axioms worker1_legacy_c18_no_penalty_or_right_restriction_or_exception

open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c121_supplemental_nonpatrimonial_right (c : MergerCase) p right
    (applicable : c.dicasteryClarificationApplicable) (listed : p ∈ c.predecessors)
    (held : c.nonPatrimonialRightOf right p.identity c.before) :
    AcquiredNonPatrimonialRightUnderDLT2024 c right :=
  ⟨applicable, p, listed, held⟩
#print axioms worker1_c121_supplemental_nonpatrimonial_right

open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c123_supplemental_private_association_donor (c : ExtinctionAllocationCase) item recipient time
    (restriction : c.c326DonorRestriction item c.entity.identity)
    (omitted : ¬ c.respectsC326DonorRestriction item c.entity.identity recipient time) :
    ¬ PreservesPrivateAssociationRightsByCanon326p2 c item recipient time :=
  fun h => omitted (h.2.1 restriction)
#print axioms worker1_c123_supplemental_private_association_donor

open CanonLaw.Stage4.LawInterpretiveMethods in
theorem worker1_legacy_c17_obscurity_without_doubt (c : Canon17Case)
    (_obscurity : c.meaningObscure c.law c.reading)
    (noDoubt : ¬ c.meaningDoubtful c.law c.reading) :
    ¬ c.doubtfulAndObscure c.law c.reading :=
  fun threshold => noDoubt threshold.1
#print axioms worker1_legacy_c17_obscurity_without_doubt

open CanonLaw.Stage4.CodeTransition in
theorem worker1_legacy_c6_penal_received_not_abrogated_by_n3 (c : AbrogationCase)
    (received : c.receivedInCode c.oldVersion c.code1983) :
    ¬ ApostolicPenalByCanon6n3 c := fun proposed => proposed.2.2.2 received
#print axioms worker1_legacy_c6_penal_received_not_abrogated_by_n3

open CanonLaw.Stage4.DoubtAndIgnorance CanonLaw.Stage4.ExpressInvalidity in
theorem worker1_legacy_c14_wider_invalidating_effect
    (c : DoubtCase) (classification : InvalidityClassification)
    (same : classification.law = c.law)
    (invalidating : ClassifiableByCanon10 classification)
    (doubt : c.doubtOfLaw c.law c.matter)
    (reading : c.invalidityReading = some .invalidatingEffectSuspended) :
    InvalidatingEffectSuspendedByCanon14 c classification :=
  ⟨doubt,same,invalidating,reading⟩
#print axioms worker1_legacy_c14_wider_invalidating_effect

open CanonLaw.Stage4.DoubtAndIgnorance CanonLaw.Stage4.ExpressInvalidity in
theorem worker1_legacy_c14_narrow_reading (c : DoubtCase)
    (classification : InvalidityClassification)
    (reading : c.invalidityReading = some .nonobligationOnly)
    (doubt : c.doubtOfLaw c.law c.matter) :
    DoesNotObligeByCanon14 c ∧ ¬ InvalidatingEffectSuspendedByCanon14 c classification := by
  refine ⟨doubt,?_⟩
  intro suspended
  have other := suspended.2.2.2
  rw [reading] at other
  cases other
#print axioms worker1_legacy_c14_narrow_reading

open CanonLaw.Stage4.CustomFormation in
theorem worker1_legacy_c23_approval_from_identified_legislator
    (c : FormationCase) legislator
    (competent : c.competentFor legislator c.law)
    (approved : c.approvesAccordingToCanons legislator c.custom) :
    ApprovedByCanon23 c :=
  Or.inl ⟨legislator,competent,Or.inr approved⟩
#print axioms worker1_legacy_c23_approval_from_identified_legislator

open CanonLaw.Stage4.CustomFormation in
theorem worker1_legacy_c26_any_competent_specific_approval
    (c : FormationCase) legislator
    (competent : c.competentFor legislator c.law)
    (specific : c.specificallyApproves legislator c.custom)
    (_noSelected : ¬ c.specificallyApproves c.legislator c.custom) :
    DurationOrApprovalByCanon26 c :=
  Or.inl ⟨legislator,competent,specific⟩
#print axioms worker1_legacy_c26_any_competent_specific_approval

open CanonLaw.Stage4.CustomAsInterpreter CanonLaw.Stage4.CustomFormation in
theorem worker1_legacy_c27_legitimate_practice_reading
    (c : CustomInterpretationCase) (scope : c.scope = .legitimateInterpretivePractice)
    (observed : c.custom.legitimatelyObserved c.custom.custom c.custom.community c.custom.observation)
    (legalPractice : c.legitimateAsInterpretiveCustom c.custom.custom c.law)
    (_noForce : ¬ QualifiedCustomByCanons23to26 c.custom) :
    EligibleInterpreterCustomByCanon27 c :=
  Or.inr ⟨scope,observed,legalPractice⟩
#print axioms worker1_legacy_c27_legitimate_practice_reading

open CanonLaw.Stage4.CustomAsInterpreter CanonLaw.Stage4.CustomFormation in
theorem worker1_legacy_c27_force_only_scope
    (c : CustomInterpretationCase) (scope : c.scope = .legallyBindingCustomOnly)
    (noForce : ¬ QualifiedCustomByCanons23to26 c.custom) :
    ¬ EligibleInterpreterCustomByCanon27 c := by
  intro eligible
  rcases eligible with qualified | ⟨practice,_,_⟩
  · exact noForce qualified
  · rw [scope] at practice
    cases practice
#print axioms worker1_legacy_c27_force_only_scope

open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c8_universal_date_and_first_instant (c : Canon8Case) t
    (before : t.tick < (c.threeMonthsAfter c.universalBaseDate).tick) :
    c.calendar.ordinalDay (c.dateOf t) <
      c.calendar.ordinalDay
        (CanonLaw.Stage4.TimeComputation.defaultFinalEndpoint c.calendar.model c.universalBaseDate (.months 3)).date + 1 := by
  rw [← c.threeMonthsDate]
  exact c.threeMonthsFirstInstant t before
#print axioms worker1_legacy_c8_universal_date_and_first_instant

open CanonLaw.Ontology CanonLaw.Stage4.LawPromulgationAndForce in
theorem worker1_legacy_c8_particular_date_and_first_instant (c : Canon8Case) t
    (before : t.tick < (c.oneMonthAfter c.promulgationDate).tick) :
    c.calendar.ordinalDay (c.dateOf t) <
      c.calendar.ordinalDay
        (CanonLaw.Stage4.TimeComputation.defaultFinalEndpoint c.calendar.model c.promulgationDate (.months 1)).date + 1 := by
  rw [← c.oneMonthDate]
  exact c.oneMonthFirstInstant t before
#print axioms worker1_legacy_c8_particular_date_and_first_instant

open CanonLaw.Stage4.CodeTransition in
theorem worker1_legacy_c5_competent_ordinary_tolerance
    (c : CustomTransitionCase) (contrary : c.relation = .contrary)
    (notReprobated : ¬ c.expresslyReprobated c.code c.custom)
    (ancient : c.centenary c.custom ∨ c.immemorial c.custom)
    (ordinary : c.competentOrdinary c.ordinary c.custom)
    (judgment : c.judgesCannotRemoveDueToCircumstances c.ordinary c.custom) :
    TolerableContraryCustomByCanon5p1 c :=
  ⟨contrary,notReprobated,ancient,ordinary,judgment⟩
#print axioms worker1_legacy_c5_competent_ordinary_tolerance

open CanonLaw.Stage4.LawSuccessionAndReception in
theorem worker1_legacy_c20_uncommenced_law_no_displacement
    (c : LawSuccessionCase)
    (notEffective : ¬ c.currentlyEffective c.later c.operativeAt) :
    ¬ DisplacedByCanon20 c :=
  fun displaced => notEffective displaced.2.2.1
#print axioms worker1_legacy_c20_uncommenced_law_no_displacement

open CanonLaw.Stage4.LawSuccessionAndReception in
theorem worker1_legacy_c20_narrow_only_derogation
    (c : LawSuccessionCase) (reading : c.protectionReading = .derogationOnly)
    (extent : c.affectedExtent = .abrogation) :
    ¬ ProtectedEarlierLawByCanon20 c := by
  intro protection
  rcases protection.2.2.2.2 with all | derogation
  · rw [reading] at all
    cases all
  · rw [extent] at derogation
    cases derogation
#print axioms worker1_legacy_c20_narrow_only_derogation


open CanonLaw.Stage4.JuridicContinuance in
theorem worker1_c120p1_completed_final_date (c : ContinuanceCase)
    (elapsed : CenturyWithoutAction c) :
    ∃ start finish, c.calendar.ordinalDay
      (CanonLaw.Stage4.TimeComputation.defaultFinalEndpoint c.calendar.model
        (c.dateAt start) (.years 100)).date <
      c.calendar.ordinalDay (c.dateAt finish) := by
  obtain ⟨start,finish,_,_,_,date,_,_⟩ := elapsed
  exact ⟨start,finish,by rw [date]; omega⟩
#print axioms worker1_c120p1_completed_final_date

open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119n1_relative_without_absolute_majority
    (c : ElectionCase) winner loser
    (default : DefaultCanon119RuleApplies c.meeting)
    (quorum : QuorumByCanon119 c.meeting)
    (firstIndecisive : Indecisive c c.first)
    (secondIndecisive : Indecisive c c.second)
    (secondHeld : c.scrutinyHeld c.eventId 2 c.second.votes)
    (thirdHeld : c.scrutinyHeld c.eventId 3 c.third.votes)
    (finalists : TopTwoAfterTwoBallots c winner loser)
    (relative : c.third.votesFor loser < c.third.votesFor winner)
    (_noAbsolute : ¬ HasAbsoluteMajority (c.third.votesFor winner) c.meeting.present.length) :
    ElectedByCanon119n1 c winner :=
  third_ballot_relative_majority_elects_candidate c winner loser default quorum
    firstIndecisive secondIndecisive secondHeld thirdHeld finalists relative
#print axioms worker1_c119n1_relative_without_absolute_majority

open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119n1_abstentions_allow_relative_illustration :
    2 < 3 ∧ ¬ HasAbsoluteMajority 3 7 := by
  unfold HasAbsoluteMajority
  decide
#print axioms worker1_c119n1_abstentions_allow_relative_illustration

open CanonLaw.Ontology CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p1_superior_excluded_from_consent
    (c : GroupConsultCase) (kind : c.kind = .consent)
    (p : PhysicalPersonId) (superior : SubjectId.physical p = c.requirement.superior)
    (_actuallyPresent : c.actualPresent c.act.id p) :
    p ∉ c.consented := superior_not_counted_as_consent_voter c kind p superior
#print axioms worker1_c127p1_superior_excluded_from_consent

open CanonLaw.Stage4.RequiredConsultation in
theorem worker1_c127p1_superior_tie_break_not_permitted
    (c : GroupConsultCase) (kind : c.kind = .consent)
    (tie : 2 * c.consented.length = c.present.length)
    (vote : c.superiorCastTieBreakVote c.act.id c.requirement.superior) :
    ¬ GroupValidityConditionByCanon127p1 c ∧
      ¬ SuperiorVotingCompliesWithCanon127p1Interpretation c :=
  ⟨half_of_attendees_cannot_supply_group_consent c kind tie, fun compliant => (compliant kind).2 vote⟩
#print axioms worker1_c127p1_superior_tie_break_not_permitted

open CanonLaw.Stage4.RequiredConsultation CanonLaw.Stage4.CollegialVoting in
theorem worker1_c127p1_group_majority_without_superior_vote
    (c : GroupConsultCase) (kind : c.kind = .consent)
    (majority : HasAbsoluteMajority c.consented.length c.present.length)
    (noVote : ¬ c.superiorCastConsentVote c.act.id c.requirement.superior)
    (noTieBreak : ¬ c.superiorCastTieBreakVote c.act.id c.requirement.superior) :
    GroupValidityConditionByCanon127p1 c ∧ SuperiorVotingCompliesWithCanon127p1Interpretation c := by
  constructor
  · rw [GroupValidityConditionByCanon127p1, kind]
    exact majority
  · exact fun _ => ⟨noVote,noTieBreak⟩
#print axioms worker1_c127p1_group_majority_without_superior_vote

open CanonLaw.Stage4.DispensationCompetence in
theorem worker1_c87p1_authentic_nonurgent_marriage_bar (c : DispensationCompetenceCase)
    first second (distinct : first ≠ second)
    (applicable : c.authentic1985InterpretationApplicable c.authority.matter.law c.authority.matter.proposedAct.issuedAt)
    (form : c.dispensesCanonicalMarriageForm c.authority.matter.proposedAct.identity c.authority.matter.law c.authority.matter.particularCase first second)
    (catholicFirst : c.catholicAt first c.authority.matter.proposedAct.issuedAt)
    (catholicSecond : c.catholicAt second c.authority.matter.proposedAct.issuedAt)
    (notUrgent : ¬ c.urgentDangerOfDeathForMarriage c.authority.matter.particularCase first second c.authority.matter.proposedAct.issuedAt) :
    ¬ BishopRouteByCanon87p1 c :=
  authentic_interpretation_bars_nonurgent_two_catholic_marriage_form_dispensation c
    ⟨applicable,first,second,distinct,form,catholicFirst,catholicSecond,notUrgent⟩
#print axioms worker1_c87p1_authentic_nonurgent_marriage_bar

open CanonLaw.Stage4.DispensationCompetence in
theorem worker1_c87p1_authentic_no_form_no_bar (c : DispensationCompetenceCase)
    (unrelated : ∀ first second, ¬ c.dispensesCanonicalMarriageForm
       c.authority.matter.proposedAct.identity c.authority.matter.law c.authority.matter.particularCase first second) :
    ¬ BarredByAuthenticInterpretationOfCanon87p1 c := by
  rintro ⟨_,first,second,_,form,_,_,_⟩
  exact unrelated first second form
#print axioms worker1_c87p1_authentic_no_form_no_bar

open CanonLaw.Stage4.DispensationCompetence in
theorem worker1_c87p1_authentic_urgent_no_specific_bar (c : DispensationCompetenceCase)
    (urgent : ∀ first second, c.urgentDangerOfDeathForMarriage c.authority.matter.particularCase first second c.authority.matter.proposedAct.issuedAt) :
    ¬ BarredByAuthenticInterpretationOfCanon87p1 c := by
  rintro ⟨_,first,second,_,_,_,_,notUrgent⟩
  exact notUrgent (urgent first second)
#print axioms worker1_c87p1_authentic_urgent_no_specific_bar

open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119n2_first_unequal_second_tied_under_second_only_reading
    (c : OtherAffairCase)
    (reading : c.tieReading = .secondTiedAfterIndecisiveFirst)
    (noYes : ¬ HasAbsoluteMajority c.first.yesVotes.length c.meeting.present.length)
    (noNo : ¬ HasAbsoluteMajority c.first.noVotes.length c.meeting.present.length)
    (_unequal : c.first.yesVotes.length ≠ c.first.noVotes.length)
    (secondTie : c.second.yesVotes.length = c.second.noVotes.length)
    (actual : c.scrutinyHeld c.meeting.collegialAct 2 c.second) :
    TwoEqualBallots c :=
  ⟨Or.inr ⟨reading,noYes,noNo⟩,secondTie,actual⟩
#print axioms worker1_c119n2_first_unequal_second_tied_under_second_only_reading

open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119n2_both_tied_reading_requires_first_tie
    (c : OtherAffairCase) (reading : c.tieReading = .bothTied)
    (unequal : c.first.yesVotes.length ≠ c.first.noVotes.length) :
    ¬ TwoEqualBallots c := by
  intro tied
  rcases tied.1 with ⟨_,first⟩ | ⟨secondOnly,_,_⟩
  · exact unequal first
  · rw [reading] at secondOnly
    cases secondOnly
#print axioms worker1_c119n2_both_tied_reading_requires_first_tie

open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c121_immediate_predecessor_state (c : MergerCase) :
    c.before.tick + 1 = c.after.tick := c.immediatePredecessorState
#print axioms worker1_c121_immediate_predecessor_state

open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c121_parish_immediate_duty_independent_valuation (c : MergerCase)
    (parishes : ParishUnionUnderDLT2025 c) item
    (acquired : AcquiredByCanon121 c item)
    (untransferred : ¬ c.patrimony.belongsTo item c.newEntity.identity c.after) :
    ImmediateTransferDutyUnderDLT2025 c item ∧ ¬ ImmediateTransferCompliesWithDLT2025 c item :=
  ⟨⟨parishes,acquired⟩,fun complies => untransferred complies.2⟩
#print axioms worker1_c121_parish_immediate_duty_independent_valuation

open CanonLaw.Stage4.JuridicPatrimony in
theorem worker1_c121_actual_merger_complies_with_immediate_parish_transfer (c : MergerCase)
    (parishes : ParishUnionUnderDLT2025 c) item (acquired : AcquiredByCanon121 c item)
    (lawful : LawfulMergerAllocationByCanon121 c) :
    ImmediateTransferCompliesWithDLT2025 c item :=
  ⟨⟨parishes,acquired⟩,lawful.1 item acquired⟩
#print axioms worker1_c121_actual_merger_complies_with_immediate_parish_transfer

open CanonLaw.Stage4.ExecutivePrescriptObservance CanonLaw.Stage4.ExecutiveSubdelegation in
theorem worker1_c135p4_missing_same_act_delegation
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c137)
    (noOrdinary : ∀ g : OrdinaryExecutiveDelegationCase, g.proposedGrant ≠ c.act)
    (noSubgrant : ∀ g : ExecutiveGrantCase, g.subdelegationAct ≠ c.act) :
    ¬ ObservanceCompliesByCanon135p4 c := by
  intro complies
  rcases delegation_observance_requires_canon137_route c relevant complies with
    ⟨g,same,_⟩ | ⟨g,same,_⟩
  · exact noOrdinary g same
  · exact noSubgrant g same
#print axioms worker1_c135p4_missing_same_act_delegation

open CanonLaw.Stage4.ExecutivePrescriptObservance CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c135p4_other_affair_authority_insufficient
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c139)
    (otherAffair : ∀ power : ConcurrentAuthorityCase, power.affair ≠ c.affair) :
    ¬ ObservanceCompliesByCanon135p4 c := by
  intro complies
  obtain ⟨power,_,same,_⟩ := concurrent_observance_requires_canon139_retention c relevant complies
  exact otherAffair power same
#print axioms worker1_c135p4_other_affair_authority_insufficient

open CanonLaw.Stage4.ExecutivePrescriptObservance CanonLaw.Stage4.ConcurrentExecutiveAuthority in
theorem worker1_c135p4_unlisted_multiple_delegate_insufficient
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c140)
    (noMember : ∀ multiple : MultipleDelegatesCase, c.exerciser ∉ multiple.delegates) :
    ¬ ObservanceCompliesByCanon135p4 c := by
  intro complies
  obtain ⟨multiple,_,member,_⟩ := multiple_observance_requires_canon140_style c relevant complies
  exact noMember multiple member
#print axioms worker1_c135p4_unlisted_multiple_delegate_insufficient

open CanonLaw.Stage4.ExecutivePrescriptObservance CanonLaw.Stage4.Governance in
theorem worker1_c135p4_missing_successive_priority
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c141)
    (noDuty : ∀ successive : SuccessiveDelegations,
      ¬ ResponsibleDelegateDutyByCanon141 successive c.event.occurredAt c.exerciser) :
    ¬ ObservanceCompliesByCanon135p4 c := by
  intro complies
  obtain ⟨successive,_,duty⟩ := successive_observance_requires_canon141_priority c relevant complies
  exact noDuty successive duty
#print axioms worker1_c135p4_missing_successive_priority

open CanonLaw.Stage4.ExecutivePrescriptObservance CanonLaw.Stage4.DelegatedPowerCessation in
theorem worker1_c135p4_ceased_delegation_needs_late_exception
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c142)
    (ceased : ∀ d : DelegationCessationCase, d.mandate.delegate = c.exerciser →
      CeasedByCanon142p1 d) (complies : ObservanceCompliesByCanon135p4 c) :
    ∃ late : LateInternalActCase, late.action = c.act ∧ ValidByCanon142p2 late := by
  rcases delegated_observance_requires_canon142_continuance_or_exception c relevant complies with
    ⟨d,actor,notCeased⟩ | exception
  · exact (notCeased (ceased d actor)).elim
  · exact exception
#print axioms worker1_c135p4_ceased_delegation_needs_late_exception

open CanonLaw.Ontology CanonLaw.Stage4.ExecutivePrescriptObservance CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c135p4_ordinary_power_lost_office_insufficient
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c143)
    (allCeased : ∀ power : OrdinaryPowerCase, c.exerciser = .physical power.holder →
      CeasedByCanon143p1 power) : ¬ ObservanceCompliesByCanon135p4 c := by
  intro complies
  obtain ⟨power,holder,notCeased,_⟩ := ordinary_observance_requires_canon143_continuance c relevant complies
  exact notCeased (allCeased power holder)
#print axioms worker1_c135p4_ordinary_power_lost_office_insufficient

open CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c135p4_ordinary_future_loss_no_cessation
    (c : OrdinaryPowerCase) (future : ∀ event time,
      c.facts.facts.eventOccurred event time → c.actualLossOfOffice event c.holder c.office c.officeTenure →
      c.assessment.tick < time.tick) :
    ¬ CeasedByCanon143p1 c := by
  rintro ⟨event,time,occurred,_,before,loss⟩
  have later := future event time occurred loss
  omega
#print axioms worker1_c135p4_ordinary_future_loss_no_cessation

open CanonLaw.Stage4.OrdinaryPowerContinuity in
theorem worker1_c135p4_unselected_known_suspension_exception
    (c : OrdinaryPowerChallengeCase) (_unselected : c.lawException = none) law
    (applies : c.applicableException law c.challenge c.power.power c.power.assessment)
    (excepts : c.exceptsSuspension law c.challenge c.power.power) :
    ¬ DefaultSuspensionByCanon143p2 c :=
  identified_exception_blocks_default_suspension c law applies excepts
#print axioms worker1_c135p4_unselected_known_suspension_exception

open CanonLaw.Stage4.ExecutivePrescriptObservance in
theorem worker1_c135p4_completed_applicable_review_all_observed
    (c : ExecutiveObservanceCase) (complete : c.applicabilityReviewed)
    (observed : ∀ p, ObservanceDutyByCanon135p4 c p → c.observed p c.act) :
    ObservanceCompliesByCanon135p4 c := ⟨complete,observed⟩
#print axioms worker1_c135p4_completed_applicable_review_all_observed
