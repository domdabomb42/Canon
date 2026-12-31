import CanonLaw.Stage4.FaithfulRights

/-! A separate historical witness for the original 1983 c.230 §1.
The 2021 replacement and the c.230 §2 temporary ministry remain separate. -/

open CanonLaw.Ontology
open CanonLaw.Stage4.FaithfulRights
open CanonLaw.Stage4.PeopleOfGod

theorem worker1_c230p1_1983_matching_stable_conferral_can_qualify
    (c : StableLayMinistryCase) (male : c.candidateSex = .male)
    (decreeQualifications : LayCandidateMeetsStableMinistryDecree c)
    (rite : c.prescribedLiturgicalRiteFor c.role.baptismalPerson.church c.ministry
      c.rite c.role.baptismalPerson.assessedAt)
    (authority : c.competentToInstitute c.institutingAuthority c.role.baptismalPerson.church
      c.ministry c.role.baptismalPerson.assessedAt)
    (actual : ActualStableMinistryConferralByCanon230p1 c) :
    QualifiedStableMinistryConferralByCanon230p1Original1983 c :=
  ⟨⟨male, decreeQualifications⟩, rite, authority, actual⟩
#print axioms worker1_c230p1_1983_matching_stable_conferral_can_qualify

theorem worker1_c230p1_1983_female_candidate_separates_historical_and_2021_routes
    (c : StableLayMinistryCase) (female : c.candidateSex = .female)
    (decreeQualifications : LayCandidateMeetsStableMinistryDecree c) :
    StableLectorAcolyteBySpiritusDomini2021 c ∧
      ¬ StableLectorAcolyteByCanon230p1Original1983 c := by
  refine ⟨decreeQualifications, ?_⟩
  intro h
  have impossible := h.1
  rw [female] at impossible
  cases impossible
#print axioms worker1_c230p1_1983_female_candidate_separates_historical_and_2021_routes

theorem worker1_c230p1_1983_unknown_classification_cannot_establish_historical_scope
    (c : StableLayMinistryCase) (unknown : c.candidateSex = .unclassified)
    (decreeQualifications : LayCandidateMeetsStableMinistryDecree c) :
    StableLectorAcolyteBySpiritusDomini2021 c ∧
      ¬ StableLectorAcolyteByCanon230p1Original1983 c := by
  refine ⟨decreeQualifications, ?_⟩
  intro h
  have impossible := h.1
  rw [unknown] at impossible
  cases impossible
#print axioms worker1_c230p1_1983_unknown_classification_cannot_establish_historical_scope

theorem worker1_c230p1_1983_exact_supplied_minimum_age_meets_age_gate
    (c : StableLayMinistryCase) (minimum : Nat)
    (male : c.candidateSex = .male) (lay : LayClassificationByCanon207p1 c.role)
    (decree : c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church
      c.decree c.ministry c.role.baptismalPerson.assessedAt)
    (policy : ∀ age, c.ageMeetsDecree c.conference c.decree c.ministry age
      c.role.baptismalPerson.assessedAt ↔ minimum <= age)
    (atMinimum : c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt = minimum)
    (qualities : c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree
      c.ministry c.role.baptismalPerson.assessedAt) :
    StableLectorAcolyteByCanon230p1Original1983 c := by
  have atLeast : minimum <= c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt := by
    rw [atMinimum]
    exact Nat.le_refl _
  exact ⟨male, lay, decree, (policy _).2 atLeast, qualities⟩
#print axioms worker1_c230p1_1983_exact_supplied_minimum_age_meets_age_gate

theorem worker1_c230p1_1983_below_supplied_minimum_age_fails_age_gate
    (c : StableLayMinistryCase) (minimum : Nat)
    (policy : ∀ age, c.ageMeetsDecree c.conference c.decree c.ministry age
      c.role.baptismalPerson.assessedAt ↔ minimum <= age)
    (below : c.ageYearsAt c.role.baptismalPerson.person c.role.baptismalPerson.assessedAt < minimum) :
    ¬ StableLectorAcolyteByCanon230p1Original1983 c :=
  fun h => Nat.not_lt_of_ge ((policy _).1 h.2.2.2.1) below
#print axioms worker1_c230p1_1983_below_supplied_minimum_age_fails_age_gate

theorem worker1_c230p1_1983_male_without_governing_decree_cannot_qualify
    (c : StableLayMinistryCase)
    (noDecree : ¬ c.conferenceDecreeGoverns c.conference c.role.baptismalPerson.church
      c.decree c.ministry c.role.baptismalPerson.assessedAt) :
    ¬ StableLectorAcolyteByCanon230p1Original1983 c :=
  fun h => noDecree h.2.2.1
#print axioms worker1_c230p1_1983_male_without_governing_decree_cannot_qualify

theorem worker1_c230p1_1983_male_without_qualifications_cannot_qualify
    (c : StableLayMinistryCase)
    (noQualities : ¬ c.qualificationsMeetDecree c.role.baptismalPerson.person c.conference c.decree
      c.ministry c.role.baptismalPerson.assessedAt) :
    ¬ StableLectorAcolyteByCanon230p1Original1983 c :=
  fun h => noQualities h.2.2.2.2
#print axioms worker1_c230p1_1983_male_without_qualifications_cannot_qualify

theorem worker1_c230p1_1983_qualification_does_not_supply_conferral
    (c : StableLayMinistryCase) (eligible : StableLectorAcolyteByCanon230p1Original1983 c)
    (incomplete : ¬ ActualStableMinistryConferralByCanon230p1 c) :
    StableLectorAcolyteByCanon230p1Original1983 c ∧
      ¬ QualifiedStableMinistryConferralByCanon230p1Original1983 c :=
  ⟨eligible, fun h => incomplete h.2.2.2⟩
#print axioms worker1_c230p1_1983_qualification_does_not_supply_conferral

theorem worker1_c230p1_1983_performed_act_with_wrong_rite_not_qualified
    (c : StableLayMinistryCase) (actual : ActualStableMinistryConferralByCanon230p1 c)
    (wrongRite : ¬ c.prescribedLiturgicalRiteFor c.role.baptismalPerson.church c.ministry
      c.rite c.role.baptismalPerson.assessedAt) :
    ActualStableMinistryConferralByCanon230p1 c ∧
      ¬ QualifiedStableMinistryConferralByCanon230p1Original1983 c :=
  ⟨actual, fun h => wrongRite h.2.1⟩
#print axioms worker1_c230p1_1983_performed_act_with_wrong_rite_not_qualified

theorem worker1_c230p1_1983_performed_act_with_unqualified_authority_not_qualified
    (c : StableLayMinistryCase) (actual : ActualStableMinistryConferralByCanon230p1 c)
    (noAuthority : ¬ c.competentToInstitute c.institutingAuthority c.role.baptismalPerson.church
      c.ministry c.role.baptismalPerson.assessedAt) :
    ActualStableMinistryConferralByCanon230p1 c ∧
      ¬ QualifiedStableMinistryConferralByCanon230p1Original1983 c :=
  ⟨actual, fun h => noAuthority h.2.2.1⟩
#print axioms worker1_c230p1_1983_performed_act_with_unqualified_authority_not_qualified

theorem worker1_c230p1_1983_lector_conferral_does_not_supply_acolyte_conferral
    (c : StableLayMinistryCase)
    (lectorConferral : QualifiedStableMinistryConferralByCanon230p1Original1983 { c with ministry := .lector })
    (noMatchingAcolyte : ¬ c.stableConferralByRite c.conferralEvent c.institutingAuthority
      c.role.baptismalPerson.person c.role.baptismalPerson.church .acolyte
      c.rite c.role.baptismalPerson.assessedAt) :
    QualifiedStableMinistryConferralByCanon230p1Original1983 { c with ministry := .lector } ∧
      ¬ QualifiedStableMinistryConferralByCanon230p1Original1983 { c with ministry := .acolyte } :=
  ⟨lectorConferral, fun h => noMatchingAcolyte h.2.2.2.2⟩
#print axioms worker1_c230p1_1983_lector_conferral_does_not_supply_acolyte_conferral

theorem worker1_c230p1_1983_unique_actual_event_cannot_be_retimed
    (c : StableLayMinistryCase) (otherTime : Instant)
    (different : otherTime ≠ c.role.baptismalPerson.assessedAt)
    (occurred : c.role.baptismalPerson.facts.facts.eventOccurred c.conferralEvent otherTime) :
    ¬ QualifiedStableMinistryConferralByCanon230p1Original1983 c :=
  fun h => different (event_unique c.role.baptismalPerson.facts c.conferralEvent otherTime
    c.role.baptismalPerson.assessedAt occurred h.2.2.2.1)
#print axioms worker1_c230p1_1983_unique_actual_event_cannot_be_retimed

theorem worker1_c230p1_1983_conferral_alone_exclusion_does_not_deny_independent_bases
    (c : StableLayMinistryCase) (h : QualifiedStableMinistryConferralByCanon230p1Original1983 c) :
    FinancialEntitlementExcludedByCanon230p1Original1983 c .conferralAlone .support ∧
    FinancialEntitlementExcludedByCanon230p1Original1983 c .conferralAlone .remuneration ∧
    (¬ FinancialEntitlementExcludedByCanon230p1Original1983 c .independentBasis .support) ∧
    (¬ FinancialEntitlementExcludedByCanon230p1Original1983 c .independentBasis .remuneration) := by
  have exclusions := original_1983_conferral_alone_excludes_support_and_remuneration_entitlement c h
  refine ⟨exclusions.1, exclusions.2, ?_, ?_⟩
  · intro claim
    cases claim
  · intro claim
    cases claim
#print axioms worker1_c230p1_1983_conferral_alone_exclusion_does_not_deny_independent_bases

theorem worker1_c230p1_1983_temporary_lector_permission_does_not_admit_female_stable_candidate
    (c : StableLayMinistryCase) (temporary : TemporaryLiturgicalCase)
    (_person : temporary.role.baptismalPerson.person = c.role.baptismalPerson.person)
    (female : c.candidateSex = .female)
    (temporaryPermission : TemporaryLectorPermissionByCanon230p2 temporary) :
    TemporaryLectorPermissionByCanon230p2 temporary ∧
      ¬ StableLectorAcolyteByCanon230p1Original1983 c := by
  refine ⟨temporaryPermission, ?_⟩
  intro h
  have impossible := h.1
  rw [female] at impossible
  cases impossible
#print axioms worker1_c230p1_1983_temporary_lector_permission_does_not_admit_female_stable_candidate

#print axioms LayCandidateMeetsStableMinistryDecree
#print axioms StableLectorAcolyteByCanon230p1Original1983
#print axioms QualifiedStableMinistryConferralByCanon230p1Original1983
#print axioms FinancialEntitlementExcludedByCanon230p1Original1983
#print axioms original_1983_stable_ministry_conferral_requires_male_lay_candidate
#print axioms original_1983_conferral_alone_excludes_support_and_remuneration_entitlement
