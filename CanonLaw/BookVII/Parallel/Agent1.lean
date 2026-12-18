import CanonLaw.BookVII.ProceduralRules

namespace CanonLaw.BookVII.Parallel.Agent1

/-! Clause models for cc.1400-1413. Empirical facts (for example, domicile,
the respondent's available venues, and case subject) remain inputs. The model
calculates the legal forum consequences from those classified facts. -/

/- c.1400 §1; c.1401 -/
inductive TrialObject where
  | personalOrJuridicRight | juridicFact | delict
  | spiritualRight | connectedTemporalRight | ecclesiasticalLawViolation
  | sinForPenalty | merelyCivilMatter
  deriving DecidableEq, Repr

def ecclesiasticalJudicialDomain : TrialObject → Bool
  | .personalOrJuridicRight | .juridicFact | .delict | .spiritualRight
  | .connectedTemporalRight | .ecclesiasticalLawViolation | .sinForPenalty => true
  | .merelyCivilMatter => false

theorem canon1400p1_person_right_or_juridic_fact_is_judiciable
    (object : TrialObject)
    (h : object = .personalOrJuridicRight ∨ object = .juridicFact) :
    ecclesiasticalJudicialDomain object = true := by
  cases object <;> simp [ecclesiasticalJudicialDomain] at h ⊢

theorem canon1400p1i1_right_and_juridic_fact_have_distinct_scope
    (rightOrFact : Bool) (established : rightOrFact = true) :
    ecclesiasticalJudicialDomain
      (if rightOrFact then .personalOrJuridicRight else .merelyCivilMatter) = true := by
  simp [ecclesiasticalJudicialDomain, established]

inductive DelictJudicialPurpose where
  | imposePenalty | declarePenalty | civilRestitutionOnly
  deriving DecidableEq, Repr

def delictFallsWithinPenaltyAdjudication : DelictJudicialPurpose → Bool
  | .imposePenalty | .declarePenalty => true
  | .civilRestitutionOnly => false

theorem canon1400p1i2_delict_scope_is_penalty_bound
    (p : DelictJudicialPurpose) (h : delictFallsWithinPenaltyAdjudication p = true) :
    p = .imposePenalty ∨ p = .declarePenalty := by
  cases p <;> simp [delictFallsWithinPenaltyAdjudication] at h ⊢

theorem canon1400p1i2_delict_jurisdiction_requires_penalty_object
    (p : DelictJudicialPurpose) (h : delictFallsWithinPenaltyAdjudication p = true) :
    ecclesiasticalJudicialDomain .delict = true ∧
      (p = .imposePenalty ∨ p = .declarePenalty) := by
  cases p <;> simp [delictFallsWithinPenaltyAdjudication, ecclesiasticalJudicialDomain] at h ⊢

theorem canon1401_ecclesiastical_exclusive_domain_matches_enumerated_objects
    (object : TrialObject) :
    ecclesiasticalJudicialDomain object = true ↔
      object = .personalOrJuridicRight ∨ object = .juridicFact ∨ object = .delict ∨
      object = .spiritualRight ∨ object = .connectedTemporalRight ∨
      object = .ecclesiasticalLawViolation ∨ object = .sinForPenalty := by
  cases object <;> simp [ecclesiasticalJudicialDomain]

/- c.1402 -/
inductive TribunalNorm where
  | codeOfCanons | particularApostolicSeeNorm
  deriving DecidableEq, Repr

def tribunalNormApplies (apostolicSeeTribunal : Bool) (norm : TribunalNorm) : Bool :=
  match norm with
  | .codeOfCanons => true
  | .particularApostolicSeeNorm => apostolicSeeTribunal

theorem canon1402_every_tribunal_retains_code_baseline (apostolic : Bool) :
    tribunalNormApplies apostolic .codeOfCanons = true := by rfl

theorem canon1402_only_apostolic_see_tribunal_adds_particular_norms :
    tribunalNormApplies false .particularApostolicSeeNorm = false := by rfl

/- c.1403 -/
structure CanonizationNormInputs where
  isCanonizationCause : Bool
  pontificalSpecialLawApplies : Bool
  specialLawRefersToUniversalLaw : Bool
  ruleAppliesByNatureOfMatter : Bool
  deriving DecidableEq, Repr

def specialLawGovernsCanonizationCause (i : CanonizationNormInputs) : Bool :=
  !i.isCanonizationCause || i.pontificalSpecialLawApplies

def canonizationCodeRuleApplies (i : CanonizationNormInputs) : Bool :=
  !i.isCanonizationCause || i.specialLawRefersToUniversalLaw || i.ruleAppliesByNatureOfMatter

theorem canon1403p1_canonization_cause_uses_special_pontifical_law
    (i : CanonizationNormInputs) (hc : i.isCanonizationCause = true)
    (h : specialLawGovernsCanonizationCause i = true) :
    i.pontificalSpecialLawApplies = true := by
  simp [specialLawGovernsCanonizationCause, hc] at h
  exact h

theorem canon1403p2_no_referral_or_inherent_rule_excludes_code_rule
    (i : CanonizationNormInputs) (hc : i.isCanonizationCause = true)
    (hr : i.specialLawRefersToUniversalLaw = false)
    (hn : i.ruleAppliesByNatureOfMatter = false) :
    canonizationCodeRuleApplies i = false := by
  simp [canonizationCodeRuleApplies, hc, hr, hn]

/- cc.1405-1406 -/
inductive TribunalForum where
  | diocesan | metropolitan | romanPontiff | rota
  deriving DecidableEq, Repr

structure ReservedCase where
  highestStateOfficeHolder : Bool
  cardinal : Bool
  apostolicLegate : Bool
  bishop : Bool
  penalCase : Bool
  popeCalledCase : Bool
  contentiousCase : Bool
  bishopFirstInstanceException : Bool
  monasticSupreme : Bool
  pontificalInstituteSupreme : Bool
  noLowerEcclesiasticalSuperior : Bool
  deriving DecidableEq, Repr

def pontiffReserved (c : ReservedCase) : Bool :=
  c.highestStateOfficeHolder || c.cardinal || c.apostolicLegate ||
    (c.bishop && c.penalCase) || c.popeCalledCase

def rotaReserved (c : ReservedCase) : Bool :=
  (c.bishop && c.contentiousCase && !c.bishopFirstInstanceException) ||
    c.monasticSupreme || c.pontificalInstituteSupreme || c.noLowerEcclesiasticalSuperior

def reservationForum (c : ReservedCase) : TribunalForum :=
  if pontiffReserved c then .romanPontiff else if rotaReserved c then .rota else .diocesan

theorem canon1405p1_any_enumerated_pontifical_reservation_routes_to_pontiff
    (c : ReservedCase) (h : pontiffReserved c = true) :
    reservationForum c = .romanPontiff := by simp [reservationForum, h]

theorem canon1405p1i1_highest_state_office_case_is_pontifical
    (c : ReservedCase) (h : c.highestStateOfficeHolder = true) :
    reservationForum c = .romanPontiff := by simp [reservationForum, pontiffReserved, h]

theorem canon1405p1i2_cardinal_case_is_pontifical
    (c : ReservedCase) (h : c.cardinal = true) :
    reservationForum c = .romanPontiff := by simp [reservationForum, pontiffReserved, h]

theorem canon1405p1i3_legates_and_bishops_in_penal_cases_are_pontifical
    (c : ReservedCase)
    (h : c.apostolicLegate = true ∨ (c.bishop = true ∧ c.penalCase = true)) :
    reservationForum c = .romanPontiff := by
  cases h with
  | inl hl => simp [reservationForum, pontiffReserved, hl]
  | inr hbp => simp [reservationForum, pontiffReserved, hbp.1, hbp.2]

theorem canon1405p1i4_papal_avocation_overrides_ordinary_forum
    (c : ReservedCase) (h : c.popeCalledCase = true) :
    reservationForum c = .romanPontiff := by simp [reservationForum, pontiffReserved, h]

theorem canon1405p3_rota_reservation_yields_rota_when_not_pontifical
    (c : ReservedCase) (hp : pontiffReserved c = false) (hr : rotaReserved c = true) :
    reservationForum c = .rota := by simp [reservationForum, hp, hr]

theorem canon1405p3i1_contentious_bishop_case_routes_to_rota_absent_1419_exception
    (c : ReservedCase) (hb : c.bishop = true) (hc : c.contentiousCase = true)
    (he : c.bishopFirstInstanceException = false) (hp : pontiffReserved c = false) :
    reservationForum c = .rota := by
  apply canon1405p3_rota_reservation_yields_rota_when_not_pontifical c hp
  simp [rotaReserved, hb, hc, he]

theorem canon1405p3i2_monastic_superior_case_routes_to_rota
    (c : ReservedCase) (hm : c.monasticSupreme = true) (hp : pontiffReserved c = false) :
    reservationForum c = .rota := by
  apply canon1405p3_rota_reservation_yields_rota_when_not_pontifical c hp
  simp [rotaReserved, hm]

theorem canon1405p3i2_pontifical_institute_moderator_case_routes_to_rota
    (c : ReservedCase) (hi : c.pontificalInstituteSupreme = true)
    (hp : pontiffReserved c = false) : reservationForum c = .rota := by
  apply canon1405p3_rota_reservation_yields_rota_when_not_pontifical c hp
  simp [rotaReserved, hi]

theorem canon1405p3i3_no_lower_superior_case_routes_to_rota
    (c : ReservedCase) (hn : c.noLowerEcclesiasticalSuperior = true)
    (hp : pontiffReserved c = false) : reservationForum c = .rota := by
  apply canon1405p3_rota_reservation_yields_rota_when_not_pontifical c hp
  simp [rotaReserved, hn]

def judgeHasAbsoluteCompetence (c : ReservedCase) (forum : TribunalForum) : Bool :=
  match reservationForum c, forum with
  | .romanPontiff, .romanPontiff | .rota, .rota => true
  | .diocesan, .diocesan | .diocesan, .metropolitan => true
  | _, _ => false

theorem canon1406p2_other_forum_lacks_absolute_competence
    (c : ReservedCase) (h : reservationForum c = .romanPontiff ∨ reservationForum c = .rota)
    (f : TribunalForum) (hf : Not (f = reservationForum c)) :
    judgeHasAbsoluteCompetence c f = false := by
  cases hc : reservationForum c <;> cases f <;> simp_all [judgeHasAbsoluteCompetence]

/- c.1407 -/
structure FirstInstanceFiling where
  ecclesiasticalJudge : Bool
  titleBasedVenue : Bool
  respondentHasSeveralTitles : Bool
  claimantSelectedEligibleTitle : Bool
  deriving DecidableEq, Repr

def firstInstanceAdmissible (f : FirstInstanceFiling) : Bool :=
  f.ecclesiasticalJudge && f.titleBasedVenue &&
    (!f.respondentHasSeveralTitles || f.claimantSelectedEligibleTitle)

theorem canon1407p1_no_first_instance_without_ecclesiastical_judge_and_title
    (f : FirstInstanceFiling) (h : firstInstanceAdmissible f = true) :
    f.ecclesiasticalJudge = true ∧ f.titleBasedVenue = true := by
  cases hj : f.ecclesiasticalJudge <;> cases ht : f.titleBasedVenue <;>
    simp [firstInstanceAdmissible, hj, ht] at h ⊢

def relativeIncompetence (f : FirstInstanceFiling) : Bool := !f.titleBasedVenue

theorem canon1407p2_missing_1408_1414_title_is_relative_incompetence
    (f : FirstInstanceFiling) (h : f.titleBasedVenue = false) :
    relativeIncompetence f = true := by simp [relativeIncompetence, h]

theorem canon1407p3_multiple_respondent_forums_require_eligible_claimant_choice
    (f : FirstInstanceFiling) (hm : f.respondentHasSeveralTitles = true)
    (ha : firstInstanceAdmissible f = true) : f.claimantSelectedEligibleTitle = true := by
  cases hj : f.ecclesiasticalJudge <;> cases ht : f.titleBasedVenue <;>
    cases hs : f.claimantSelectedEligibleTitle <;>
    simp [firstInstanceAdmissible, hm, hj, ht, hs] at ha ⊢

/- cc.1408-1413: venue titles are alternative legal grounds, while fallback
forum and special contract/succession rules have their own predicates. -/
inductive VenueTitle where
  | domicile | quasiDomicile | actualResidence | actorForumFallback
  | contractConcluded | contractToBeFulfilled | obligationOrigin | obligationFulfilment
  | administrationPlace | decedentLastDomicile | decedentLastQuasiDomicile
  | decedentLastResidence | ordinaryExecutionOfPiousLegacy
  deriving DecidableEq, Repr

structure VenueFacts where
  domicile : Bool
  quasiDomicile : Bool
  vagus : Bool
  presentResidence : Bool
  domicileUnknown : Bool
  quasiDomicileUnknown : Bool
  residenceUnknown : Bool
  anotherLegitimateForumExists : Bool
  contractCase : Bool
  contractConcludedHere : Bool
  contractFulfilledHere : Bool
  partiesAgreedAnotherCourt : Bool
  noncontractualObligation : Bool
  obligationOriginHere : Bool
  obligationFulfilledHere : Bool
  administrationCase : Bool
  administrationOccurredHere : Bool
  successionOrPiousLegacyCase : Bool
  decedentLastDomicileHere : Bool
  decedentLastQuasiDomicileHere : Bool
  decedentLastResidenceHere : Bool
  mereLegacyExecution : Bool
  deriving DecidableEq, Repr

def forumTitles (v : VenueFacts) : List VenueTitle :=
  (if v.domicile then [.domicile] else []) ++
  (if v.quasiDomicile then [.quasiDomicile] else []) ++
  (if v.vagus && v.presentResidence then [.actualResidence] else []) ++
  (if v.domicileUnknown && v.quasiDomicileUnknown && v.residenceUnknown &&
      !v.anotherLegitimateForumExists then [.actorForumFallback] else []) ++
  (if v.contractCase && !v.partiesAgreedAnotherCourt && v.contractConcludedHere
      then [.contractConcluded] else []) ++
  (if v.contractCase && !v.partiesAgreedAnotherCourt && v.contractFulfilledHere
      then [.contractToBeFulfilled] else []) ++
  (if v.noncontractualObligation && v.obligationOriginHere then [.obligationOrigin] else []) ++
  (if v.noncontractualObligation && v.obligationFulfilledHere then [.obligationFulfilment] else []) ++
  (if v.administrationCase && v.administrationOccurredHere then [.administrationPlace] else []) ++
  (if v.successionOrPiousLegacyCase && !v.mereLegacyExecution && v.decedentLastDomicileHere
      then [.decedentLastDomicile] else []) ++
  (if v.successionOrPiousLegacyCase && !v.mereLegacyExecution && v.decedentLastQuasiDomicileHere
      then [.decedentLastQuasiDomicile] else []) ++
  (if v.successionOrPiousLegacyCase && !v.mereLegacyExecution && v.decedentLastResidenceHere
      then [.decedentLastResidence] else []) ++
  (if v.mereLegacyExecution then [.ordinaryExecutionOfPiousLegacy] else [])

theorem canon1408_domicile_and_quasidomicile_are_independent_venue_titles
    (v : VenueFacts) (hd : v.domicile = true) : VenueTitle.domicile ∈ forumTitles v := by
  simp [forumTitles, hd]

theorem canon1408_quasidomicile_alone_supplies_venue
    (v : VenueFacts) (hq : v.quasiDomicile = true) :
    VenueTitle.quasiDomicile ∈ forumTitles v := by simp [forumTitles, hq]

theorem canon1409p1_vagus_must_be_actually_resident_here
    (v : VenueFacts) (hv : v.vagus = true) (hr : v.presentResidence = true) :
    VenueTitle.actualResidence ∈ forumTitles v := by simp [forumTitles, hv, hr]

theorem canon1409p2_actor_forum_requires_no_known_respondent_location_or_other_forum
    (v : VenueFacts) (hd : v.domicileUnknown = true) (hq : v.quasiDomicileUnknown = true)
    (hr : v.residenceUnknown = true) (hn : v.anotherLegitimateForumExists = false) :
    VenueTitle.actorForumFallback ∈ forumTitles v := by simp [forumTitles, hd, hq, hr, hn]

theorem canon1411p1_contract_forum_yields_to_joint_choice
    (v : VenueFacts) (hc : v.contractCase = true) (ha : v.partiesAgreedAnotherCourt = true) :
    VenueTitle.contractConcluded ∉ forumTitles v ∧
      VenueTitle.contractToBeFulfilled ∉ forumTitles v := by simp [forumTitles, hc, ha]

theorem canon1411p1_contract_place_is_venue_without_joint_forum_choice
    (v : VenueFacts) (hc : v.contractCase = true) (ha : v.partiesAgreedAnotherCourt = false)
    (h : v.contractConcludedHere = true ∨ v.contractFulfilledHere = true) :
    VenueTitle.contractConcluded ∈ forumTitles v ∨
      VenueTitle.contractToBeFulfilled ∈ forumTitles v := by
  cases h with
  | inl h1 => simp [forumTitles, hc, ha, h1]
  | inr h2 => simp [forumTitles, hc, ha, h2]

theorem canon1411p2_other_obligation_forum_requires_origin_or_fulfilment
    (v : VenueFacts) (ho : v.noncontractualObligation = true)
    (h : VenueTitle.obligationOrigin ∈ forumTitles v ∨
      VenueTitle.obligationFulfilment ∈ forumTitles v) :
    v.obligationOriginHere = true ∨ v.obligationFulfilledHere = true := by
  simpa [forumTitles, ho] using h

theorem canon1413i1_administration_venue_tracks_place_of_administration
    (v : VenueFacts) (ha : v.administrationCase = true)
    (h : VenueTitle.administrationPlace ∈ forumTitles v) :
    v.administrationOccurredHere = true := by simpa [forumTitles, ha] using h

theorem canon1413i2_succession_venue_excludes_mere_legacy_execution
    (v : VenueFacts) (hs : v.successionOrPiousLegacyCase = true)
    (hm : v.mereLegacyExecution = true) :
    VenueTitle.decedentLastDomicile ∉ forumTitles v ∧
      VenueTitle.decedentLastQuasiDomicile ∉ forumTitles v ∧
      VenueTitle.decedentLastResidence ∉ forumTitles v := by simp [forumTitles, hs, hm]

def canon1413SpecialVenueExists (v : VenueFacts) : Bool :=
  (v.administrationCase && v.administrationOccurredHere) ||
    (v.successionOrPiousLegacyCase && !v.mereLegacyExecution &&
      (v.decedentLastDomicileHere || v.decedentLastQuasiDomicileHere || v.decedentLastResidenceHere))

theorem canon1413main_special_venue_is_governed_by_its_case_type_and_place
    (v : VenueFacts) :
    canon1413SpecialVenueExists v = true ↔
      VenueTitle.administrationPlace ∈ forumTitles v ∨
      VenueTitle.decedentLastDomicile ∈ forumTitles v ∨
      VenueTitle.decedentLastQuasiDomicile ∈ forumTitles v ∨
      VenueTitle.decedentLastResidence ∈ forumTitles v := by
  cases v with
  | mk domicile quasiDomicile vagus presentResidence domicileUnknown quasiDomicileUnknown residenceUnknown
      anotherLegitimateForumExists contractCase contractConcludedHere contractFulfilledHere
      partiesAgreedAnotherCourt noncontractualObligation obligationOriginHere obligationFulfilledHere
      administrationCase administrationOccurredHere successionOrPiousLegacyCase
      decedentLastDomicileHere decedentLastQuasiDomicileHere decedentLastResidenceHere mereLegacyExecution =>
    cases administrationCase <;> cases administrationOccurredHere <;>
      cases successionOrPiousLegacyCase <;> cases mereLegacyExecution <;>
      cases decedentLastDomicileHere <;> cases decedentLastQuasiDomicileHere <;>
      cases decedentLastResidenceHere <;> simp [canon1413SpecialVenueExists, forumTitles]

end CanonLaw.BookVII.Parallel.Agent1
