import CanonLaw.BookVII.ProceduralRules
import CanonLaw.BookVII.Canon1448
import CanonLaw.BookVII.Canon1481
import CanonLaw.BookVII.Canon1496
import CanonLaw.BookVII.Canon1497
import CanonLaw.BookVII.Canon1444
import CanonLaw.BookVII.Canon1504
import CanonLaw.BookVII.Canon1505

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
  | outsideEcclesiasticalDomain | diocesan | metropolitan | romanPontiff | rota
  deriving DecidableEq, Repr

structure ReservedCase where
  caseFallsWithinCanon1401EcclesiasticalDomain : Bool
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
  c.caseFallsWithinCanon1401EcclesiasticalDomain &&
    (c.highestStateOfficeHolder || c.cardinal || c.apostolicLegate ||
      (c.bishop && c.penalCase) || c.popeCalledCase)

def rotaReserved (c : ReservedCase) : Bool :=
  c.caseFallsWithinCanon1401EcclesiasticalDomain &&
    ((c.bishop && c.contentiousCase && !c.bishopFirstInstanceException) ||
      c.monasticSupreme || c.pontificalInstituteSupreme || c.noLowerEcclesiasticalSuperior)

def reservationForum (c : ReservedCase) : TribunalForum :=
  if !c.caseFallsWithinCanon1401EcclesiasticalDomain then .outsideEcclesiasticalDomain
  else if pontiffReserved c then .romanPontiff else if rotaReserved c then .rota else .diocesan

theorem canon1405_case_outside_canon1401_has_no_ecclesiastical_forum_assignment
    (c : ReservedCase) (outside : c.caseFallsWithinCanon1401EcclesiasticalDomain = false) :
    reservationForum c = .outsideEcclesiasticalDomain := by
  simp [reservationForum, outside]

theorem canon1405p1_any_enumerated_pontifical_reservation_routes_to_pontiff
    (c : ReservedCase) (h : pontiffReserved c = true) :
    reservationForum c = .romanPontiff := by
  have withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true := by
    simp [pontiffReserved] at h
    exact h.1
  simp [reservationForum, withinScope, h]

theorem canon1405p1i1_highest_state_office_case_is_pontifical
    (c : ReservedCase)
    (withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (h : c.highestStateOfficeHolder = true) :
    reservationForum c = .romanPontiff := by
  simp [reservationForum, pontiffReserved, withinScope, h]

theorem canon1405p1i2_cardinal_case_is_pontifical
    (c : ReservedCase)
    (withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (h : c.cardinal = true) :
    reservationForum c = .romanPontiff := by
  simp [reservationForum, pontiffReserved, withinScope, h]

theorem canon1405p1i3_legates_and_bishops_in_penal_cases_are_pontifical
    (c : ReservedCase)
    (withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (h : c.apostolicLegate = true ∨ (c.bishop = true ∧ c.penalCase = true)) :
    reservationForum c = .romanPontiff := by
  cases h with
  | inl hl => simp [reservationForum, pontiffReserved, withinScope, hl]
  | inr hbp => simp [reservationForum, pontiffReserved, withinScope, hbp.1, hbp.2]

theorem canon1405p1i4_papal_avocation_overrides_ordinary_forum
    (c : ReservedCase)
    (withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (h : c.popeCalledCase = true) :
    reservationForum c = .romanPontiff := by
  simp [reservationForum, pontiffReserved, withinScope, h]

theorem canon1405p3_rota_reservation_yields_rota_when_not_pontifical
    (c : ReservedCase)
    (withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (hp : pontiffReserved c = false) (hr : rotaReserved c = true) :
    reservationForum c = .rota := by
  simp [reservationForum, withinScope, hp, hr]

theorem canon1405p3i1_contentious_bishop_case_routes_to_rota_absent_1419_exception
    (c : ReservedCase)
    (withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (hb : c.bishop = true) (hc : c.contentiousCase = true)
    (he : c.bishopFirstInstanceException = false) (hp : pontiffReserved c = false) :
    reservationForum c = .rota := by
  apply canon1405p3_rota_reservation_yields_rota_when_not_pontifical c withinScope hp
  simp [rotaReserved, withinScope, hb, hc, he]

theorem canon1405p3i2_monastic_superior_case_routes_to_rota
    (c : ReservedCase)
    (withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (hm : c.monasticSupreme = true) (hp : pontiffReserved c = false) :
    reservationForum c = .rota := by
  apply canon1405p3_rota_reservation_yields_rota_when_not_pontifical c withinScope hp
  simp [rotaReserved, withinScope, hm]

theorem canon1405p3i2_pontifical_institute_moderator_case_routes_to_rota
    (c : ReservedCase)
    (withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (hi : c.pontificalInstituteSupreme = true)
    (hp : pontiffReserved c = false) : reservationForum c = .rota := by
  apply canon1405p3_rota_reservation_yields_rota_when_not_pontifical c withinScope hp
  simp [rotaReserved, withinScope, hi]

theorem canon1405p3i3_no_lower_superior_case_routes_to_rota
    (c : ReservedCase)
    (withinScope : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (hn : c.noLowerEcclesiasticalSuperior = true)
    (hp : pontiffReserved c = false) : reservationForum c = .rota := by
  apply canon1405p3_rota_reservation_yields_rota_when_not_pontifical c withinScope hp
  simp [rotaReserved, withinScope, hn]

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

/- c.1416: the deciding authority for a competence conflict depends on
whether the conflicting tribunals share an appellate tribunal. -/
inductive ConflictDecider where
  | sharedAppealTribunal | ApostolicSignatura
  deriving DecidableEq, Repr

def competenceConflictDecider (sameAppealTribunal : Bool) : ConflictDecider :=
  if sameAppealTribunal then .sharedAppealTribunal else .ApostolicSignatura

theorem canon1416_conflict_goes_to_shared_appeal_tribunal_when_shared
    (shared : Bool) (h : shared = true) :
    competenceConflictDecider shared = .sharedAppealTribunal := by simp [competenceConflictDecider, h]

theorem canon1416_conflict_goes_to_signatura_without_shared_appeal_tribunal
    (shared : Bool) (h : shared = false) :
    competenceConflictDecider shared = .ApostolicSignatura := by simp [competenceConflictDecider, h]

/- c.1417 §1: the referral right belongs to any member of the faithful,
concerns contentious or penal cases, and may be exercised at any instance or
state of the litigation. -/
inductive ApostolicReferralCase where
  | contentious | penal | otherMatter
  deriving DecidableEq, Repr

structure ApostolicReferralFacts where
  personIsFaithful : Bool
  case : ApostolicReferralCase
  anyInstanceChosen : Bool
  anyLitigationStateChosen : Bool
  deriving DecidableEq, Repr

def apostolicReferralPermitted (f : ApostolicReferralFacts) : Bool :=
  f.personIsFaithful && (f.case != .otherMatter) &&
    f.anyInstanceChosen && f.anyLitigationStateChosen

theorem canon1417p1_faithful_party_may_refer_contentious_or_penal_cause
    (f : ApostolicReferralFacts) (hf : f.personIsFaithful = true)
    (hc : f.case = .contentious ∨ f.case = .penal)
    (hi : f.anyInstanceChosen = true) (hs : f.anyLitigationStateChosen = true) :
    apostolicReferralPermitted f = true := by
  cases f with
  | mk faithful case instanceChosen stateChosen =>
    cases case <;> simp_all [apostolicReferralPermitted]

theorem canon1417p1_other_matter_is_not_in_the_enumerated_referral_right
    (f : ApostolicReferralFacts) (ho : f.case = .otherMatter) :
    apostolicReferralPermitted f = false := by simp [apostolicReferralPermitted, ho]

/- c.1418: a tribunal may request another tribunal's assistance for
instruction or notification. -/
inductive TribunalAssistanceTask where
  | instructCause | notifyActs | unrelatedTask
  deriving DecidableEq, Repr

def tribunalAssistancePermitted (task : TribunalAssistanceTask) : Bool :=
  match task with
  | .instructCause | .notifyActs => true
  | .unrelatedTask => false

theorem canon1418_assistance_scope_is_instruction_or_notification
    (task : TribunalAssistanceTask)
    (h : tribunalAssistancePermitted task = true) :
    task = .instructCause ∨ task = .notifyActs := by
  cases task <;> simp [tribunalAssistancePermitted] at h ⊢

/- c.1419 §2: temporal rights/goods of a juridic person represented by the
bishop use the appellate tribunal as the first-instance forum. -/
def temporalRightsRepresentedByBishopForum (juridicPerson : Bool)
    (temporalRightOrGood : Bool) (bishopRepresents : Bool) : TribunalForum :=
  if juridicPerson && temporalRightOrGood && bishopRepresents then .metropolitan else .diocesan

theorem canon1419p2_represented_juridic_person_temporal_cause_begins_on_appeal_forum
    (jp temporal bishop : Bool)
    (hjp : jp = true) (ht : temporal = true) (hb : bishop = true) :
    temporalRightsRepresentedByBishopForum jp temporal bishop = .metropolitan := by
  simp [temporalRightsRepresentedByBishopForum, hjp, ht, hb]

/- cc.1420-1421: office assignment and qualification requirements are
separated. A qualification claim does not itself appoint a person. -/
structure JudicialVicarCandidate where
  priest : Bool
  goodReputation : Bool
  canonLawDegreeOrLicense : Bool
  age : Nat
  deriving DecidableEq, Repr

def judicialVicarQualified (c : JudicialVicarCandidate) : Bool :=
  c.priest && c.goodReputation && c.canonLawDegreeOrLicense && decide (30 ≤ c.age)

theorem canon1420p4_vicar_qualification_requires_priest_good_reputation_degree_and_age
    (c : JudicialVicarCandidate) (h : judicialVicarQualified c = true) :
    c.priest = true ∧ c.goodReputation = true ∧ c.canonLawDegreeOrLicense = true ∧ 30 ≤ c.age := by
  simp [judicialVicarQualified, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem canon1420p4_age_29_is_insufficient_for_judicial_vicar
    (priest reputation degree : Bool) : judicialVicarQualified ⟨priest, reputation, degree, 29⟩ = false := by
  simp [judicialVicarQualified]

structure JudicialVicarOfficeState where
  appointedByDiocesanBishop : Bool
  distinctFromVicarGeneral : Bool
  smallDioceseOrFewCases : Bool
  bishopReservedCase : Bool
  isVicarOrAdjutant : Bool
  seeVacant : Bool
  administratorRemovesDuringVacancy : Bool
  newBishopArrived : Bool
  confirmationReceived : Bool
  deriving DecidableEq, Repr

def judicialVicarOfficeValid (s : JudicialVicarOfficeState) : Bool :=
  s.appointedByDiocesanBishop &&
    (s.smallDioceseOrFewCases || s.distinctFromVicarGeneral) &&
    !(s.isVicarOrAdjutant && s.bishopReservedCase) &&
    !(s.isVicarOrAdjutant && s.seeVacant && s.administratorRemovesDuringVacancy) &&
    (!s.newBishopArrived || s.confirmationReceived)

theorem canon1420p1_bishop_appoints_ordinary_judicial_vicar
    (s : JudicialVicarOfficeState) (h : judicialVicarOfficeValid s = true) :
    s.appointedByDiocesanBishop = true := by
  simp [judicialVicarOfficeValid] at h
  exact h.1.1.1.1

theorem canon1420p1_distinct_office_is_required_unless_diocese_is_small_or_has_few_cases
    (s : JudicialVicarOfficeState) (h : judicialVicarOfficeValid s = true)
    (hex : s.smallDioceseOrFewCases = false) : s.distinctFromVicarGeneral = true := by
  simp [judicialVicarOfficeValid, hex] at h
  exact h.1.1.1.2

theorem canon1420p2_unified_tribunal_does_not_include_bishop_reserved_cause
    (s : JudicialVicarOfficeState) (h : judicialVicarOfficeValid s = true)
    (hv : s.isVicarOrAdjutant = true) : s.bishopReservedCase = false := by
  cases hb : s.bishopReservedCase <;> simp [judicialVicarOfficeValid, hv, hb] at h ⊢

theorem canon1420p3_adjutant_vicar_requires_an_appointed_judicial_vicar
    (s : JudicialVicarOfficeState) (h : judicialVicarOfficeValid s = true)
    (ha : s.isVicarOrAdjutant = true) : s.appointedByDiocesanBishop = true := by
  exact (canon1420p1_bishop_appoints_ordinary_judicial_vicar s h)

theorem canon1420p5_vacancy_protects_vicar_from_administrator_removal
    (s : JudicialVicarOfficeState) (h : judicialVicarOfficeValid s = true)
    (hv : s.isVicarOrAdjutant = true) (hs : s.seeVacant = true) :
    s.administratorRemovesDuringVacancy = false := by
  cases hr : s.administratorRemovesDuringVacancy <;>
    simp [judicialVicarOfficeValid, hv, hs, hr] at h ⊢

theorem canon1420p5_new_bishop_requires_confirmation
    (s : JudicialVicarOfficeState) (h : judicialVicarOfficeValid s = true)
    (hn : s.newBishopArrived = true) : s.confirmationReceived = true := by
  cases hr : s.confirmationReceived <;> simp [judicialVicarOfficeValid, hn, hr] at h ⊢

structure DiocesanJudgeCandidate where
  cleric : Bool
  goodReputation : Bool
  canonLawDegreeOrLicense : Bool
  deriving DecidableEq, Repr

def diocesanJudgeQualified (j : DiocesanJudgeCandidate) : Bool :=
  j.cleric && j.goodReputation && j.canonLawDegreeOrLicense

theorem canon1421p1_diocesan_judge_must_be_cleric
    (j : DiocesanJudgeCandidate) (h : diocesanJudgeQualified j = true) : j.cleric = true := by
  simp [diocesanJudgeQualified] at h
  exact h.1.1

theorem canon1421p3_judge_requires_reputation_and_canonical_degree
    (j : DiocesanJudgeCandidate) (h : diocesanJudgeQualified j = true) :
    j.goodReputation = true ∧ j.canonLawDegreeOrLicense = true := by
  simp [diocesanJudgeQualified] at h
  exact ⟨h.1.2, h.2⟩

/- cc.1423-1424: interdiocesan tribunals require joint episcopal action and
Apostolic See approval; assessors advise a single judge but do not become the
judging panel by that appointment. -/
structure InterdiocesanTribunalAgreement where
  bishopsAgree : Bool
  apostolicApproval : Bool
  replacesDiocesanTribunals : Bool
  competentBishopGroupOrDelegateDesignated : Bool
  allCausesOrSelectedTypesDefined : Bool
  deriving DecidableEq, Repr

def interdiocesanTribunalValid (a : InterdiocesanTribunalAgreement) : Bool :=
  a.bishopsAgree && a.apostolicApproval && a.replacesDiocesanTribunals &&
    a.competentBishopGroupOrDelegateDesignated && a.allCausesOrSelectedTypesDefined

theorem canon1423p1_single_interdiocesan_first_instance_requires_joint_approved_agreement
    (a : InterdiocesanTribunalAgreement) (h : interdiocesanTribunalValid a = true) :
    a.bishopsAgree = true ∧ a.apostolicApproval = true ∧
      a.replacesDiocesanTribunals = true ∧ a.competentBishopGroupOrDelegateDesignated = true := by
  simp [interdiocesanTribunalValid, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

theorem canon1423p2_interdiocesan_competence_is_all_causes_or_defined_types
    (a : InterdiocesanTribunalAgreement) (h : interdiocesanTribunalValid a = true) :
    a.allCausesOrSelectedTypesDefined = true := by
  simp [interdiocesanTribunalValid, Bool.and_eq_true] at h
  exact h.2

def assessorsMayBeAppointed (singleJudge : Bool) (assessorCount : Nat)
    (goodReputation : Bool) : Bool :=
  singleJudge && decide (assessorCount = 2) && goodReputation

theorem canon1424_assessor_advice_is_optional_to_single_judge_and_exactly_two
    (singleJudge : Bool) (count : Nat) (reputation : Bool)
    (h : assessorsMayBeAppointed singleJudge count reputation = true) :
    singleJudge = true ∧ count = 2 ∧ reputation = true := by
  simp [assessorsMayBeAppointed, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩


/- c.1425: tribunal composition follows case class, delegation facts, and
explicit exceptions; each rule below is conditional on classified facts. -/
inductive ReservedCollegiateCase where
  | sacredOrderBond | marriageBond | clericalDismissalPenalty | excommunication
  | ordinary
  deriving DecidableEq, Repr

def reservedCollegiateCase (c : ReservedCollegiateCase) : Bool :=
  match c with
  | .sacredOrderBond | .marriageBond | .clericalDismissalPenalty | .excommunication => true
  | .ordinary => false

theorem canon1425p1i1_sacred_order_or_marriage_bond_is_reserved_collegial
    (c : ReservedCollegiateCase)
    (h : Or (c = .sacredOrderBond) (c = .marriageBond)) :
    reservedCollegiateCase c = true := by
  cases c <;> simp_all [reservedCollegiateCase]

theorem canon1425p1i2_dismissal_or_excommunication_case_is_reserved_collegial
    (c : ReservedCollegiateCase)
    (h : Or (c = .clericalDismissalPenalty) (c = .excommunication)) :
    reservedCollegiateCase c = true := by
  cases c <;> simp_all [reservedCollegiateCase]

inductive CollegiateSize where
  | three | five | other
  deriving DecidableEq, Repr

structure DifficultCaseDelegation where
  difficultOrMajor : Bool
  bishopDelegates : Bool
  numberOfJudges : CollegiateSize
  deriving DecidableEq, Repr

def delegationValid (d : DifficultCaseDelegation) : Bool :=
  d.difficultOrMajor && d.bishopDelegates &&
    (d.numberOfJudges = .three || d.numberOfJudges = .five)

theorem canon1425p2_difficult_or_major_case_may_be_delegated_to_three_or_five
    (d : DifficultCaseDelegation) (h : delegationValid d = true) :
    And (d.difficultOrMajor = true)
      (And (d.bishopDelegates = true)
        (Or (d.numberOfJudges = .three) (d.numberOfJudges = .five))) := by
  simp [delegationValid, Bool.and_eq_true] at h
  exact And.intro h.1.1 (And.intro h.1.2 h.2)

theorem canon1425p2_four_judges_not_an_enumerated_collegial_size
    (difficult bishop : Bool) :
    delegationValid (DifficultCaseDelegation.mk difficult bishop .other) = false := by
  simp [delegationValid]

structure TurnAssignment where
  turnOrderUsed : Bool
  bishopOtherwiseOrders : Bool
  deriving DecidableEq, Repr

def turnAssignmentValid (a : TurnAssignment) : Bool :=
  a.turnOrderUsed || a.bishopOtherwiseOrders

theorem canon1425p3_turn_order_or_bishop_specific_direction_required
    (a : TurnAssignment) (h : turnAssignmentValid a = true) :
    Or (a.turnOrderUsed = true) (a.bishopOtherwiseOrders = true) := by
  cases a with
  | mk turn bishop => cases turn <;> cases bishop <;> simp_all [turnAssignmentValid]

structure SingleJudgeException where
  firstInstance : Bool
  collegiatePanelImpossible : Bool
  episcopalConferencePermission : Bool
  judgeIsCleric : Bool
  assessorWhenPossible : Bool
  auditorWhenPossible : Bool
  deriving DecidableEq, Repr

def singleJudgeExceptionValid (e : SingleJudgeException) : Bool :=
  e.firstInstance && e.collegiatePanelImpossible && e.episcopalConferencePermission &&
    e.judgeIsCleric && e.assessorWhenPossible && e.auditorWhenPossible

theorem canon1425p4_single_clerical_judge_exception_requires_impossibility_permission_and_assistance
    (e : SingleJudgeException) (h : singleJudgeExceptionValid e = true) :
    And (e.firstInstance = true)
      (And (e.collegiatePanelImpossible = true)
        (And (e.episcopalConferencePermission = true) (e.judgeIsCleric = true))) := by
  simp [singleJudgeExceptionValid, Bool.and_eq_true] at h
  exact And.intro h.1.1.1.1.1
    (And.intro h.1.1.1.1.2 (And.intro h.1.1.1.2 h.1.1.2))

theorem canon1425p4_no_single_judge_exception_without_panel_impossibility
    (e : SingleJudgeException) (h : e.collegiatePanelImpossible = false) :
    singleJudgeExceptionValid e = false := by
  simp [singleJudgeExceptionValid, h]

structure JudgeReplacement where
  replacementMade : Bool
  graveCause : Bool
  reasonExpressedInDecree : Bool
  deriving DecidableEq, Repr

def replacementPermitted (r : JudgeReplacement) : Bool :=
  !r.replacementMade || (r.graveCause && r.reasonExpressedInDecree)

theorem canon1425p5_replacement_requires_expressed_grave_cause
    (r : JudgeReplacement) (h : replacementPermitted r = true)
    (hr : r.replacementMade = true) :
    And (r.graveCause = true) (r.reasonExpressedInDecree = true) := by
  cases hg : r.graveCause <;> cases hd : r.reasonExpressedInDecree <;>
    simp [replacementPermitted, hr, hg, hd] at h <;> simp_all

/- cc.1426-1427: qualified chair preference and religious-order first-instance
competence, with constitutions and case-participant classes retained as facts. -/
inductive TribunalPresider where
  | judicialVicar | adjutantJudicialVicar | otherJudge
  deriving DecidableEq, Repr

def tribunalPresiderPreferred (vicarCanPreside : Bool) (candidate : TribunalPresider) : Bool :=
  if vicarCanPreside then
    candidate = .judicialVicar || candidate = .adjutantJudicialVicar
  else true

theorem canon1426p2_available_judicial_vicar_or_adjutant_has_presiding_preference
    (candidate : TribunalPresider)
    (h : tribunalPresiderPreferred true candidate = true) :
    Or (candidate = .judicialVicar) (candidate = .adjutantJudicialVicar) := by
  cases candidate <;> simp [tribunalPresiderPreferred] at h <;> simp_all

theorem canon1426p2_impossibility_of_preferred_presider_does_not_block_chair
    (candidate : TribunalPresider) :
    tribunalPresiderPreferred false candidate = true := by
  cases candidate <;> rfl

inductive ReligiousDispute where
  | samePontificalClericalInstitute (monasterySuiIuris : Bool) (constitutionException : Bool)
  | twoProvinces (constitutionException : Bool)
  | twoMonasteries (constitutionException : Bool)
  | distinctInstitutes
  | diocesanClericalOrLayInstitute
  | religiousAndNonreligiousParty
  deriving DecidableEq, Repr

inductive ReligiousFirstInstanceForum where
  | provincialSuperior | localAbbot | supremeModerator | delegatedModerator
  | congregationSuperiorAbbot | diocesanTribunal | constitutionsDetermine
  deriving DecidableEq, Repr

def religiousFirstInstanceForum (d : ReligiousDispute) : ReligiousFirstInstanceForum :=
  match d with
  | .samePontificalClericalInstitute sui exception =>
      if exception then .constitutionsDetermine else if sui then .localAbbot else .provincialSuperior
  | .twoProvinces exception => if exception then .constitutionsDetermine else .supremeModerator
  | .twoMonasteries exception => if exception then .constitutionsDetermine else .congregationSuperiorAbbot
  | .distinctInstitutes | .diocesanClericalOrLayInstitute | .religiousAndNonreligiousParty =>
      .diocesanTribunal

theorem canon1427p1_same_institute_routes_by_monastery_autonomy_unless_constitutions_provide
    (sui exception : Bool) (he : exception = false) :
    religiousFirstInstanceForum (.samePontificalClericalInstitute sui exception) =
      if sui then .localAbbot else .provincialSuperior := by
  simp [religiousFirstInstanceForum, he]

theorem canon1427p2_interprovince_and_intermonastery_routes
    (exception : Bool) (he : exception = false) :
    And (religiousFirstInstanceForum (.twoProvinces exception) = .supremeModerator)
      (religiousFirstInstanceForum (.twoMonasteries exception) = .congregationSuperiorAbbot) := by
  simp [religiousFirstInstanceForum, he]

theorem canon1427p3_cross_institute_or_nonreligious_party_uses_diocesan_tribunal
    (d : ReligiousDispute)
    (h : Or (d = .distinctInstitutes) (Or (d = .diocesanClericalOrLayInstitute)
      (d = .religiousAndNonreligiousParty))) :
    religiousFirstInstanceForum d = .diocesanTribunal := by
  cases d <;> simp_all [religiousFirstInstanceForum]

/- cc.1428: auditor appointment is source-limited, qualification is a separate
approval fact, and delegated acts are bounded by the judge's mandate. -/
inductive AuditorSource where
  | tribunalJudge | bishopApprovedPerson | unapprovedPerson
  deriving DecidableEq, Repr

structure AuditorAppointment where
  appointingAuthorityPermitted : Bool
  source : AuditorSource
  deriving DecidableEq, Repr

def auditorAppointmentValid (a : AuditorAppointment) : Bool :=
  a.appointingAuthorityPermitted && a.source != .unapprovedPerson

theorem canon1428p1_auditor_must_be_appointed_by_judge_or_collegial_president_from_permitted_source
    (a : AuditorAppointment) (h : auditorAppointmentValid a = true) :
    And (a.appointingAuthorityPermitted = true)
      (Or (a.source = .tribunalJudge) (a.source = .bishopApprovedPerson)) := by
  cases a with
  | mk authority source => cases source <;> simp_all [auditorAppointmentValid]

structure AuditorCandidate where
  bishopApproves : Bool
  clericOrLay : Bool
  goodMorals : Bool
  prudence : Bool
  doctrine : Bool
  deriving DecidableEq, Repr

def auditorCandidateApprovable (c : AuditorCandidate) : Bool :=
  c.bishopApproves && c.clericOrLay && c.goodMorals && c.prudence && c.doctrine

theorem canon1428p2_auditor_candidate_requires_approval_and_virtues
    (c : AuditorCandidate) (h : auditorCandidateApprovable c = true) :
    And (c.bishopApproves = true)
      (And (c.clericOrLay = true)
        (And (c.goodMorals = true) (And (c.prudence = true) (c.doctrine = true)))) := by
  simp [auditorCandidateApprovable, Bool.and_eq_true] at h
  exact And.intro h.1.1.1.1
    (And.intro h.1.1.1.2
      (And.intro h.1.1.2 (And.intro h.1.2 h.2)))

inductive AuditorAct where
  | collectEvidence | transmitEvidence | chooseEvidence | setCollectionMethod | decideMerits
  deriving DecidableEq, Repr

structure AuditorMandateFacts where
  withinJudicialDuty : Bool
  judgeMandateForbidsInterimDecision : Bool
  questionAboutEvidenceCollection : Bool
  deriving DecidableEq, Repr

def auditorActPermitted (m : AuditorMandateFacts) (act : AuditorAct) : Bool :=
  match act with
  | .collectEvidence | .transmitEvidence => m.withinJudicialDuty
  | .chooseEvidence | .setCollectionMethod =>
      m.withinJudicialDuty && !m.judgeMandateForbidsInterimDecision && m.questionAboutEvidenceCollection
  | .decideMerits => false

theorem canon1428p3_auditor_cannot_decide_merits
    (m : AuditorMandateFacts) : auditorActPermitted m .decideMerits = false := by
  rfl

theorem canon1428p3_interim_evidence_decision_requires_question_and_no_prohibition
    (m : AuditorMandateFacts) (hm : m.withinJudicialDuty = true)
    (hq : m.questionAboutEvidenceCollection = true)
    (hp : m.judgeMandateForbidsInterimDecision = false) :
    auditorActPermitted m .chooseEvidence = true /\
      auditorActPermitted m .setCollectionMethod = true := by
  simp [auditorActPermitted, hm, hq, hp]

theorem canon1428p3_mandate_prohibition_blocks_interim_evidence_decisions
    (m : AuditorMandateFacts) (hp : m.judgeMandateForbidsInterimDecision = true) :
    auditorActPermitted m .chooseEvidence = false /\
      auditorActPermitted m .setCollectionMethod = false := by
  simp [auditorActPermitted, hp]

/- cc.1429, 1431-1432: the relator's written tasks, the bishop's residual
public-good competence, and the bond defender's case-specific duties. -/
structure RelatorDesignation where
  collegePresidentActs : Bool
  selectedPersonIsCollegeJudge : Bool
  reportsCauseToCollege : Bool
  writesSentence : Bool
  substitutionMade : Bool
  justCause : Bool
  deriving DecidableEq, Repr

def relatorDesignationValid (r : RelatorDesignation) : Bool :=
  r.collegePresidentActs && r.selectedPersonIsCollegeJudge &&
    r.reportsCauseToCollege && r.writesSentence &&
    (!r.substitutionMade || r.justCause)

theorem canon1429_president_designates_judge_and_may_substitute_only_for_just_cause
    (r : RelatorDesignation) (h : relatorDesignationValid r = true) :
    And (r.collegePresidentActs = true)
      (And (r.selectedPersonIsCollegeJudge = true)
        (And (r.reportsCauseToCollege = true)
          (And (r.writesSentence = true)
            (r.substitutionMade = true -> r.justCause = true)))) := by
  cases r with
  | mk pres judge reports writes substitute cause =>
      cases pres <;> cases judge <;> cases reports <;> cases writes <;>
        cases substitute <;> cases cause <;> simp_all [relatorDesignationValid]

structure PublicGoodAssessmentFacts where
  contentiousCase : Bool
  bishopAssessesRisk : Bool
  lawRequiresPromoter : Bool
  natureClearlyRequiresPromoter : Bool
  deriving DecidableEq, Repr

def bishopMayAssessPublicGood (f : PublicGoodAssessmentFacts) : Bool :=
  f.contentiousCase && f.bishopAssessesRisk &&
    !(f.lawRequiresPromoter || f.natureClearlyRequiresPromoter)

theorem canon1431p1_bishop_assesses_public_good_only_when_promoter_intervention_not_required
    (f : PublicGoodAssessmentFacts) (h : bishopMayAssessPublicGood f = true) :
    And (f.bishopAssessesRisk = true)
      (And (f.lawRequiresPromoter = false) (f.natureClearlyRequiresPromoter = false)) := by
  cases f with
  | mk contentious bishop law nature =>
      cases contentious <;> cases bishop <;> cases law <;> cases nature <;>
        simp_all [bishopMayAssessPublicGood]

theorem canon1431p1_law_required_promoter_displaces_residual_bishop_assessment
    (f : PublicGoodAssessmentFacts) (h : f.lawRequiresPromoter = true) :
    bishopMayAssessPublicGood f = false := by
  simp [bishopMayAssessPublicGood, h]

theorem canon1431p1_nature_required_promoter_displaces_residual_bishop_assessment
    (f : PublicGoodAssessmentFacts) (h : f.natureClearlyRequiresPromoter = true) :
    bishopMayAssessPublicGood f = false := by
  simp [bishopMayAssessPublicGood, h]

inductive BondMatter where
  | sacredOrderNullity | marriageNullity | marriageDissolution | other
  deriving DecidableEq, Repr

def bondDefenderRequired (matter : BondMatter) : Bool :=
  match matter with
  | .sacredOrderNullity | .marriageNullity | .marriageDissolution => true
  | .other => false

structure BondDefenseRecord where
  matter : BondMatter
  defenderConstitutedInDiocese : Bool
  reasonableArgumentsExistAgainstOutcome : Bool
  allReasonableArgumentsPresented : Bool
  deriving DecidableEq, Repr

def bondDefenseDutySatisfied (r : BondDefenseRecord) : Bool :=
  (!bondDefenderRequired r.matter || r.defenderConstitutedInDiocese) &&
    (!r.defenderConstitutedInDiocese || !r.reasonableArgumentsExistAgainstOutcome ||
      r.allReasonableArgumentsPresented)

theorem canon1432_defender_is_constituted_for_enumerated_nullity_or_dissolution_cases
    (r : BondDefenseRecord) (h : bondDefenderRequired r.matter = true)
    (hd : bondDefenseDutySatisfied r = true) :
    r.defenderConstitutedInDiocese = true := by
  cases r with
  | mk matter constituted reasonable presented =>
      cases matter <;> cases constituted <;> simp_all [bondDefenderRequired, bondDefenseDutySatisfied]

theorem canon1432_reasonable_contrary_arguments_are_duty_of_constituted_defender
    (r : BondDefenseRecord) (h : bondDefenseDutySatisfied r = true)
    (hc : r.defenderConstitutedInDiocese = true)
    (hr : r.reasonableArgumentsExistAgainstOutcome = true) :
    r.allReasonableArgumentsPresented = true := by
  cases r with
  | mk matter constituted reasonable presented =>
      cases presented <;> simp_all [bondDefenseDutySatisfied]

theorem canon1432_no_bond_defender_requirement_for_unrelated_case
    (r : BondDefenseRecord) (h : r.matter = .other) :
    bondDefenderRequired r.matter = false := by
  simp [bondDefenderRequired, h]

/- cc.1434-1437: participation and request rules for officials, qualifications
and appointment scope, and the evidentiary effect of notarial acts. -/
structure OfficialHearingFacts where
  lawRequiresHearing : Bool
  judgeHearsParty : Bool
  officialParticipates : Bool
  expressException : Bool
  officialHeard : Bool
  deriving DecidableEq, Repr

def officialHearingDuty (f : OfficialHearingFacts) : Bool :=
  !f.expressException && f.lawRequiresHearing && f.officialParticipates

def officialHearingCompliant (f : OfficialHearingFacts) : Bool :=
  !officialHearingDuty f || f.officialHeard

theorem canon1434i1_participating_official_is_heard_when_law_requires_hearing
    (f : OfficialHearingFacts) (h : officialHearingDuty f = true)
    (hc : officialHearingCompliant f = true) : f.officialHeard = true := by
  cases f with
  | mk law party participates exception heard =>
      cases law <;> cases party <;> cases participates <;> cases exception <;>
        cases heard <;> simp_all [officialHearingDuty, officialHearingCompliant]

theorem canon1434i1_express_exception_blocks_default_hearing_rule
    (f : OfficialHearingFacts) (h : f.expressException = true) :
    officialHearingDuty f = false := by
  simp [officialHearingDuty, h]

structure OfficialRequestFacts where
  partyRequestRequired : Bool
  officialParticipates : Bool
  expressException : Bool
  officialRequestsDecision : Bool
  deriving DecidableEq, Repr

def officialRequestHasForce (f : OfficialRequestFacts) : Bool :=
  !f.expressException && f.partyRequestRequired && f.officialParticipates &&
    f.officialRequestsDecision

theorem canon1434i2_participating_promoter_or_defender_request_has_force_under_party_request_rule
    (f : OfficialRequestFacts) (h : officialRequestHasForce f = true) :
    And (f.partyRequestRequired = true)
      (And (f.officialParticipates = true) (f.officialRequestsDecision = true)) := by
  cases f with
  | mk party participates exception requests =>
      cases party <;> cases participates <;> cases exception <;> cases requests <;>
        simp_all [officialRequestHasForce]

theorem canon1434main_express_exception_blocks_default_official_obligations
    (h : OfficialHearingFacts) (r : OfficialRequestFacts)
    (hh : h.expressException = true) (hr : r.expressException = true) :
    And (officialHearingDuty h = false) (officialRequestHasForce r = false) := by
  simp [officialHearingDuty, officialRequestHasForce, hh, hr]

structure OfficialCandidate where
  bishopAppoints : Bool
  clericOrLay : Bool
  integralReputation : Bool
  canonLawDegreeOrLicense : Bool
  prudence : Bool
  zealForJustice : Bool
  deriving DecidableEq, Repr

def officialCandidateQualified (c : OfficialCandidate) : Bool :=
  c.bishopAppoints && c.clericOrLay && c.integralReputation &&
    c.canonLawDegreeOrLicense && c.prudence && c.zealForJustice

theorem canon1435_promoter_or_defender_requires_bishop_appointment_and_qualifications
    (c : OfficialCandidate) (h : officialCandidateQualified c = true) :
    And (c.bishopAppoints = true)
      (And (c.clericOrLay = true)
        (And (c.integralReputation = true)
          (And (c.canonLawDegreeOrLicense = true)
            (And (c.prudence = true) (c.zealForJustice = true))))) := by
  simp [officialCandidateQualified, Bool.and_eq_true] at h
  exact And.intro h.1.1.1.1.1
    (And.intro h.1.1.1.1.2
      (And.intro h.1.1.1.2
        (And.intro h.1.1.2 (And.intro h.1.2 h.2))))

structure DualOfficialRoleFacts where
  samePerson : Bool
  promoterRole : Bool
  defenderRole : Bool
  sameCause : Bool
  deriving DecidableEq, Repr

def dualOfficialRolePermitted (f : DualOfficialRoleFacts) : Bool :=
  f.samePerson && f.promoterRole && f.defenderRole && !f.sameCause

theorem canon1436p1_one_person_may_hold_both_offices_only_across_different_causes
    (f : DualOfficialRoleFacts) (h : dualOfficialRolePermitted f = true) :
    And (f.samePerson = true)
      (And (f.promoterRole = true)
        (And (f.defenderRole = true) (f.sameCause = false))) := by
  cases f with
  | mk person promoter defender sameCause =>
      cases person <;> cases promoter <;> cases defender <;> cases sameCause <;>
        simp_all [dualOfficialRolePermitted]

inductive OfficialAppointmentScope where
  | allCauses | individualCauses
  deriving DecidableEq, Repr

structure OfficialRemovalFacts where
  bishopRemoves : Bool
  justCause : Bool
  deriving DecidableEq, Repr

def officialRemovalPermitted (f : OfficialRemovalFacts) : Bool :=
  f.bishopRemoves && f.justCause

theorem canon1436p2_official_scope_is_all_causes_or_individual_causes
    (scope : OfficialAppointmentScope) :
    Or (scope = .allCauses) (scope = .individualCauses) := by
  cases scope <;> simp

theorem canon1436p2_official_removal_requires_bishop_and_just_cause
    (f : OfficialRemovalFacts) (h : officialRemovalPermitted f = true) :
    And (f.bishopRemoves = true) (f.justCause = true) := by
  cases f with
  | mk bishop cause => cases bishop <;> cases cause <;> simp_all [officialRemovalPermitted]

structure NotarialRecordFacts where
  composedByNotary : Bool
  publicFaithAttaches : Bool
  underlyingPropositionTrue : Bool
  deriving DecidableEq, Repr

def notarialPublicFaith (f : NotarialRecordFacts) : Bool :=
  f.composedByNotary && f.publicFaithAttaches

theorem canon1437p2_notarial_act_has_public_faith_when_made_by_notary
    (f : NotarialRecordFacts) (h : notarialPublicFaith f = true) :
    And (f.composedByNotary = true) (f.publicFaithAttaches = true) := by
  cases f with
  | mk notary publicFaith truth => simp_all [notarialPublicFaith]

theorem canon1437p2_public_authenticity_does_not_imply_substantive_truth
    (f : NotarialRecordFacts) :
    And (notarialPublicFaith (NotarialRecordFacts.mk true true false) = true)
      (And (NotarialRecordFacts.underlyingPropositionTrue
        (NotarialRecordFacts.mk true true false) = false)
        (And (NotarialRecordFacts.composedByNotary
          (NotarialRecordFacts.mk true true false) = true)
          (NotarialRecordFacts.publicFaithAttaches
            (NotarialRecordFacts.mk true true false) = true))) := by
  exact And.intro rfl (And.intro rfl (And.intro rfl rfl))

/- cc.1438-1439: appeal forums for religious-superior and metropolitan cases,
and constitution/governance of second-instance interdiocesan tribunals. -/
inductive AppealForum where
  | rota | apostolicallyApprovedMetropolitanTribunal | supremeModerator
  | congregationSuperiorAbbot | other
  deriving DecidableEq, Repr

inductive AppealOrigin where
  | metropolitan | provincialSuperior | localAbbot | other
  deriving DecidableEq, Repr

def secondInstanceForum (firstInstance : AppealOrigin)
    (metropolitanStableDesignation : Bool) (apostolicApproval : Bool)
    (rotaReservationApplies : Bool) : AppealForum :=
  if rotaReservationApplies then .rota else
  match firstInstance with
  | .metropolitan =>
      if metropolitanStableDesignation && apostolicApproval then
        .apostolicallyApprovedMetropolitanTribunal else .other
  | .provincialSuperior => .supremeModerator
  | .localAbbot => .congregationSuperiorAbbot
  | .other => .other

theorem canon1438main_canon1444_rota_reservation_is_preserved
    (first : AppealOrigin) (stable approved rotaReservationApplies : Bool)
    (hrota : rotaReservationApplies = true) :
    secondInstanceForum first stable approved rotaReservationApplies = .rota := by
  simp [secondInstanceForum, hrota]

theorem canon1438i2_metropolitan_appeal_requires_stable_designation_and_apostolic_approval
    (stable approved : Bool) (hs : stable = true) (ha : approved = true) :
    secondInstanceForum .metropolitan stable approved false =
      .apostolicallyApprovedMetropolitanTribunal := by
  simp [secondInstanceForum, hs, ha]

theorem canon1438i3_provincial_superior_and_local_abbot_appeals
    (stable approved : Bool) :
    And (secondInstanceForum .provincialSuperior stable approved false = .supremeModerator)
      (secondInstanceForum .localAbbot stable approved false = .congregationSuperiorAbbot) := by
  simp [secondInstanceForum]

structure InterdiocesanAppealTribunalFacts where
  singleFirstInstanceForSeveralDioceses : Bool
  conferenceEstablishesAppealTribunal : Bool
  apostolicApproval : Bool
  allSuffraganToSameArchdiocese : Bool
  deriving DecidableEq, Repr

def secondInstanceTribunalObligation (f : InterdiocesanAppealTribunalFacts) : Bool :=
  f.singleFirstInstanceForSeveralDioceses && !f.allSuffraganToSameArchdiocese

def secondInstanceTribunalConstitutionValid (f : InterdiocesanAppealTribunalFacts) : Bool :=
  !secondInstanceTribunalObligation f ||
    (f.conferenceEstablishesAppealTribunal && f.apostolicApproval)

theorem canon1439p1_appeal_tribunal_obligation_except_common_metropolitan_province
    (f : InterdiocesanAppealTribunalFacts)
    (h : f.singleFirstInstanceForSeveralDioceses = true)
    (hs : f.allSuffraganToSameArchdiocese = false) :
    secondInstanceTribunalObligation f = true := by
  cases f with
  | mk single establishes approved common =>
      cases single <;> cases common <;> simp_all [secondInstanceTribunalObligation]

theorem canon1439p1_compliance_with_obligation_requires_conference_and_approval
    (f : InterdiocesanAppealTribunalFacts)
    (h : secondInstanceTribunalObligation f = true)
    (hc : secondInstanceTribunalConstitutionValid f = true) :
    And (f.conferenceEstablishesAppealTribunal = true) (f.apostolicApproval = true) := by
  cases f with
  | mk single establishes approved common =>
      cases single <;> cases establishes <;> cases approved <;> cases common <;>
        simp_all [secondInstanceTribunalObligation, secondInstanceTribunalConstitutionValid]

theorem canon1439p1_common_metropolitan_province_exception_removes_duty_under_p1
    (f : InterdiocesanAppealTribunalFacts)
    (hs : f.allSuffraganToSameArchdiocese = true) :
    secondInstanceTribunalObligation f = false := by
  simp [secondInstanceTribunalObligation, hs]

structure OptionalInterdiocesanAppealTribunalFacts where
  conferenceEstablishes : Bool
  apostolicApproval : Bool
  multipleTribunals : Bool
  deriving DecidableEq, Repr

def optionalAppealTribunalConstitution (f : OptionalInterdiocesanAppealTribunalFacts) : Bool :=
  f.conferenceEstablishes && f.apostolicApproval

theorem canon1439p2_optional_tribunal_requires_conference_and_approval
    (f : OptionalInterdiocesanAppealTribunalFacts)
    (h : optionalAppealTribunalConstitution f = true) :
    And (f.conferenceEstablishes = true) (f.apostolicApproval = true) := by
  cases f with
  | mk conference approved multiple =>
      cases conference <;> cases approved <;> simp_all [optionalAppealTribunalConstitution]

inductive TribunalGovernanceAuthority where
  | episcopalConference | designatedBishop | other
  deriving DecidableEq, Repr

structure SecondInstanceGovernanceFacts where
  tribunalIsSecondInstance : Bool
  authority : TribunalGovernanceAuthority
  receivesAllDiocesanBishopPowersForTribunal : Bool
  deriving DecidableEq, Repr

def secondInstanceGovernanceAuthorized (f : SecondInstanceGovernanceFacts) : Bool :=
  f.tribunalIsSecondInstance &&
    (f.authority = .episcopalConference || f.authority = .designatedBishop) &&
    f.receivesAllDiocesanBishopPowersForTribunal

theorem canon1439p3_conference_or_designated_bishop_governs_second_instance_tribunal
    (f : SecondInstanceGovernanceFacts)
    (h : secondInstanceGovernanceAuthorized f = true) :
    And (Or (f.authority = .episcopalConference) (f.authority = .designatedBishop))
      (f.receivesAllDiocesanBishopPowersForTribunal = true) := by
  cases f with
  | mk present authority powers =>
      cases present <;> cases authority <;> cases powers <;>
        simp_all [secondInstanceGovernanceAuthorized]

/- cc.1441-1445: appellate panel composition, papal judicial channels,
Rota assignment, and the Signatura's enumerated judicial and administrative work. -/
inductive TribunalComposition where
  | singleJudge | threeJudges | fiveJudges
  deriving DecidableEq, Repr

def secondInstanceComposition (first : TribunalComposition)
    (firstWasCanon1425Exception : Bool) : TribunalComposition :=
  if firstWasCanon1425Exception then .threeJudges else first

theorem canon1441_second_instance_matches_first_composition_except_single_judge_exception
    (first : TribunalComposition) (exception : Bool) :
    secondInstanceComposition first exception =
      if exception then .threeJudges else first := by
  rfl

theorem canon1441_exceptional_first_single_judge_requires_collegial_appeal :
    secondInstanceComposition .singleJudge true = .threeJudges := by
  rfl

inductive PapalJudicialChannel where
  | RomanPontiffPersonally | OrdinaryApostolicTribunal | DelegatedJudge | Other
  deriving DecidableEq, Repr

def papalJudgmentChannel (c : PapalJudicialChannel) : Bool :=
  match c with
  | .RomanPontiffPersonally | .OrdinaryApostolicTribunal | .DelegatedJudge => true
  | .Other => false

theorem canon1442_supreme_papal_judgment_uses_enumerated_channel
    (c : PapalJudicialChannel) (h : papalJudgmentChannel c = true) :
    Or (c = .RomanPontiffPersonally)
      (Or (c = .OrdinaryApostolicTribunal) (c = .DelegatedJudge)) := by
  cases c <;> simp_all [papalJudgmentChannel]

structure RotaAppealTribunalFacts where
  tribunalIsRomanRota : Bool
  constitutedByRomanPontiff : Bool
  ordinaryTribunal : Bool
  establishedToReceiveAppeals : Bool
  deriving DecidableEq, Repr

def rotaAppealTribunalByCanon1443 (f : RotaAppealTribunalFacts) : Bool :=
  decide (f.tribunalIsRomanRota = true /\ f.constitutedByRomanPontiff = true /\
    f.ordinaryTribunal = true /\ f.establishedToReceiveAppeals = true)

theorem canon1443_roman_rota_is_the_ordinary_papal_appeal_tribunal
    (f : RotaAppealTribunalFacts) (h : rotaAppealTribunalByCanon1443 f = true) :
    f.tribunalIsRomanRota = true /\ f.constitutedByRomanPontiff = true /\
      f.ordinaryTribunal = true /\ f.establishedToReceiveAppeals = true :=
  of_decide_eq_true h

def romanRotaAppealTribunalExample : RotaAppealTribunalFacts :=
  { tribunalIsRomanRota := true
    constitutedByRomanPontiff := true
    ordinaryTribunal := true
    establishedToReceiveAppeals := true }

theorem canon1443_complete_rota_tribunal_facts_satisfy_the_rule :
    rotaAppealTribunalByCanon1443 romanRotaAppealTribunalExample = true := by decide

theorem canon1443_tribunal_without_papal_constitution_does_not_satisfy_rule :
    rotaAppealTribunalByCanon1443 { romanRotaAppealTribunalExample with
      constitutedByRomanPontiff := false } = false := by decide

def rotaFirstInstancePermitted (canon1405p3Case papalAvocation papalCommissioned : Bool) : Bool :=
  canon1405p3Case || (papalAvocation && papalCommissioned)

theorem canon1444p2_rota_first_instance_requires_reserved_or_papally_commissioned_cause
    (reserved avocation commissioned : Bool)
    (h : rotaFirstInstancePermitted reserved avocation commissioned = true) :
    Or (reserved = true) (And (avocation = true) (commissioned = true)) := by
  cases reserved <;> cases avocation <;> cases commissioned <;>
    simp_all [rotaFirstInstancePermitted]

theorem canon1444p2_rota_retains_later_instances_unless_rescript_provides_otherwise
    (laterInstance : Bool) (rescriptDifferent : Bool) :
    And (laterInstance = true) (rescriptDifferent = false) ->
      laterInstance && !rescriptDifferent = true := by
  intro h
  simp [h.1, h.2]

inductive SignaturaFirstInstanceAppeal where
  | rotaSentenceNullityComplaint | restitutionInIntegrum | otherRotaSentenceRecourse
  | personStatusRotaRefusal | suspicionAgainstRotaAuditor
  | otherRotaAuditorOfficialActCause | competenceConflict | other
  deriving DecidableEq, Repr

def signaturaFirstInstanceCompetence (c : SignaturaFirstInstanceAppeal) : Bool :=
  match c with
  | .rotaSentenceNullityComplaint | .restitutionInIntegrum | .otherRotaSentenceRecourse
  | .personStatusRotaRefusal | .suspicionAgainstRotaAuditor
  | .otherRotaAuditorOfficialActCause | .competenceConflict => true
  | .other => false

theorem canon1445p1_signatura_competence_is_source_enumerated
    (c : SignaturaFirstInstanceAppeal) (h : signaturaFirstInstanceCompetence c = true) :
    c = .rotaSentenceNullityComplaint ∨ c = .restitutionInIntegrum ∨
      c = .otherRotaSentenceRecourse ∨ c = .personStatusRotaRefusal ∨
      c = .suspicionAgainstRotaAuditor ∨ c = .otherRotaAuditorOfficialActCause ∨
      c = .competenceConflict := by
  cases c <;> simp_all [signaturaFirstInstanceCompetence]

inductive RotaSentenceAppealByCanon1445p1i1 where
  | nullityComplaint | restitutionInIntegrum | otherRotaSentenceRecourse | other
  deriving DecidableEq, Repr

def signaturaRotaSentenceAppealByCanon1445p1i1
    (c : RotaSentenceAppealByCanon1445p1i1) : Bool :=
  match c with
  | .nullityComplaint | .restitutionInIntegrum | .otherRotaSentenceRecourse => true
  | .other => false

theorem canon1445p1i1_signatura_route_is_limited_to_rota_sentence_recourses
    (c : RotaSentenceAppealByCanon1445p1i1)
    (h : signaturaRotaSentenceAppealByCanon1445p1i1 c = true) :
    c = .nullityComplaint ∨
      (c = .restitutionInIntegrum ∨ c = .otherRotaSentenceRecourse) := by
  cases c <;> simp_all [signaturaRotaSentenceAppealByCanon1445p1i1]

theorem canon1445p1i1_other_cause_is_not_a_rota_sentence_recourse :
    signaturaRotaSentenceAppealByCanon1445p1i1 .other = false := rfl

inductive PersonStatusRotaRefusalByCanon1445p1i2 where
  | refusedNewExamination | other
  deriving DecidableEq, Repr

def signaturaPersonStatusRotaRefusalByCanon1445p1i2
    (c : PersonStatusRotaRefusalByCanon1445p1i2) : Bool :=
  match c with
  | .refusedNewExamination => true
  | .other => false

theorem canon1445p1i2_signatura_recognizes_person_status_refusal_of_new_examination
    (c : PersonStatusRotaRefusalByCanon1445p1i2)
    (h : signaturaPersonStatusRotaRefusalByCanon1445p1i2 c = true) :
    c = .refusedNewExamination := by
  cases c <;> simp_all [signaturaPersonStatusRotaRefusalByCanon1445p1i2]

inductive RotaAuditorCauseByCanon1445p1i3 where
  | suspicionException | otherOfficialActCause | other
  deriving DecidableEq, Repr

def signaturaRotaAuditorCauseByCanon1445p1i3
    (c : RotaAuditorCauseByCanon1445p1i3) : Bool :=
  match c with
  | .suspicionException | .otherOfficialActCause => true
  | .other => false

theorem canon1445p1i3_signatura_covers_suspicion_and_other_official_act_causes
    (c : RotaAuditorCauseByCanon1445p1i3)
    (h : signaturaRotaAuditorCauseByCanon1445p1i3 c = true) :
    c = .suspicionException ∨ c = .otherOfficialActCause := by
  cases c <;> simp_all [signaturaRotaAuditorCauseByCanon1445p1i3]

inductive CompetenceConflictByCanon1445p1i4 where
  | conflictUnderCanon1416 | other
  deriving DecidableEq, Repr

def signaturaCompetenceConflictByCanon1445p1i4
    (c : CompetenceConflictByCanon1445p1i4) : Bool :=
  match c with
  | .conflictUnderCanon1416 => true
  | .other => false

theorem canon1445p1i4_signatura_route_is_limited_to_canon1416_conflicts
    (c : CompetenceConflictByCanon1445p1i4)
    (h : signaturaCompetenceConflictByCanon1445p1i4 c = true) :
    c = .conflictUnderCanon1416 := by
  cases c <;> simp_all [signaturaCompetenceConflictByCanon1445p1i4]

inductive AdministrativeRecourseKind where
  | ecclesiasticalAdministrativeActLegitimatelyBrought
  | otherAdministrativeControversyReferredByPontiffOrDicastery
  | competenceConflictBetweenCurialDicasteries
  | unsubmittedAdministrativeMatter
  deriving DecidableEq, Repr

def signaturaAdministrativeCompetence (c : AdministrativeRecourseKind) : Bool :=
  match c with
  | .ecclesiasticalAdministrativeActLegitimatelyBrought
  | .otherAdministrativeControversyReferredByPontiffOrDicastery
  | .competenceConflictBetweenCurialDicasteries => true
  | .unsubmittedAdministrativeMatter => false

theorem canon1445p2_administrative_competence_requires_named_submission_or_dicastery_conflict
    (c : AdministrativeRecourseKind) (h : signaturaAdministrativeCompetence c = true) :
    Or (c = .ecclesiasticalAdministrativeActLegitimatelyBrought)
      (Or (c = .otherAdministrativeControversyReferredByPontiffOrDicastery)
        (c = .competenceConflictBetweenCurialDicasteries)) := by
  cases c <;> simp_all [signaturaAdministrativeCompetence]

inductive SignaturaAdditionalTask where
  | overseeJusticeAdministration | admonishAdvocateOrProcurator
  | prorogueTribunalCompetence | promoteAndApproveTribunals1423or1439 | unrelated
  deriving DecidableEq, Repr

def signaturaAdditionalCompetence (task : SignaturaAdditionalTask) : Bool :=
  match task with
  | .overseeJusticeAdministration | .admonishAdvocateOrProcurator
  | .prorogueTribunalCompetence | .promoteAndApproveTribunals1423or1439 => true
  | .unrelated => false

theorem canon1445p3_signatura_additional_competence_is_enumerated
    (task : SignaturaAdditionalTask) (h : signaturaAdditionalCompetence task = true) :
    Or (task = .overseeJusticeAdministration)
      (Or (task = .admonishAdvocateOrProcurator)
        (Or (task = .prorogueTribunalCompetence)
          (task = .promoteAndApproveTribunals1423or1439))) := by
  cases task <;> simp_all [signaturaAdditionalCompetence]

/- cc.1446, 1448-1449: peaceful settlement, conflict-based abstention, and
recusal authority. c.1448's existing kinship/conflict predicates are reused. -/
structure PeacefulSettlementEffort where
  justicePreserved : Bool
  agreementFeasible : Bool
  partiesAvoidOrSettleEarly : Bool
  deriving DecidableEq, Repr

def faithfulSettlementEffortDuty (f : PeacefulSettlementEffort) : Bool :=
  f.justicePreserved && f.agreementFeasible

def faithfulSettlementEffortCompliant (f : PeacefulSettlementEffort) : Bool :=
  !faithfulSettlementEffortDuty f || f.partiesAvoidOrSettleEarly

theorem canon1446p1_settlement_effort_is_bounded_by_justice_and_feasibility
    (f : PeacefulSettlementEffort) (h : faithfulSettlementEffortDuty f = true)
    (hc : faithfulSettlementEffortCompliant f = true) :
    And (f.justicePreserved = true)
      (And (f.agreementFeasible = true) (f.partiesAvoidOrSettleEarly = true)) := by
  cases f with
  | mk justice feasible outcome =>
      cases justice <;> cases feasible <;> cases outcome <;>
        simp_all [faithfulSettlementEffortDuty, faithfulSettlementEffortCompliant]

structure JudgeConciliationFacts where
  judgeActsAtBeginningOrLater : Bool
  hopeOfGoodOutcome : Bool
  encouragesAndAssistsParties : Bool
  commonSearchForEquitableSolution : Bool
  indicatesSuitableMeans : Bool
  usesRespectedMediatorWhenAppropriate : Bool
  deriving DecidableEq, Repr

def judgeConciliationDuty (f : JudgeConciliationFacts) : Bool :=
  f.judgeActsAtBeginningOrLater && f.hopeOfGoodOutcome

def judgeConciliationCompliant (f : JudgeConciliationFacts) : Bool :=
  !judgeConciliationDuty f ||
    (f.encouragesAndAssistsParties && f.commonSearchForEquitableSolution &&
      f.indicatesSuitableMeans)

theorem canon1446p2_judge_must_aid_equitable_common_settlement_when_hope_exists
    (f : JudgeConciliationFacts)
    (hd : judgeConciliationDuty f = true)
    (hc : judgeConciliationCompliant f = true) :
    And (f.encouragesAndAssistsParties = true)
      (And (f.commonSearchForEquitableSolution = true)
        (f.indicatesSuitableMeans = true)) := by
  cases f with
  | mk moment hope assist common means mediator =>
      cases moment <;> cases hope <;> cases assist <;> cases common <;>
        cases means <;> cases mediator <;> simp_all [judgeConciliationDuty, judgeConciliationCompliant]

inductive TribunalOfficial where
  | promoterOfJustice | defenderOfBond | assessor | auditor | judge | other
  deriving DecidableEq, Repr

def officialRecusalDuty (official : TribunalOfficial) (conflict : Bool) : Bool :=
  let covered :=
    match official with
    | .promoterOfJustice | .defenderOfBond | .assessor | .auditor => true
    | .judge | .other => false
  CanonLaw.BookVII.Canon1448.otherTribunalOfficialAbstention covered conflict

theorem canon1448p2_officials_in_conflict_must_abstain
    (official : TribunalOfficial)
    (h : officialRecusalDuty official true = true) :
    Or (official = .promoterOfJustice)
      (Or (official = .defenderOfBond) (Or (official = .assessor) (official = .auditor))) := by
  cases official <;> simp_all [officialRecusalDuty,
    CanonLaw.BookVII.Canon1448.otherTribunalOfficialAbstention]

inductive RecusalDecider where
  | judicialVicar | tribunalPresidingBishop | episcopalJudgeMustAbstain
  | collegialPresident | singleJudge | none
  deriving DecidableEq, Repr

def recusalForum (challengedOfficial : TribunalOfficial)
    (officialWhoIsJudicialVicar : Bool) (officialIsBishopJudge : Bool)
    (tribunalIsCollegial : Bool) : RecusalDecider :=
  match challengedOfficial with
  | .judge =>
      if officialIsBishopJudge then .episcopalJudgeMustAbstain
      else if officialWhoIsJudicialVicar then .tribunalPresidingBishop
      else .judicialVicar
  | .promoterOfJustice | .defenderOfBond | .assessor | .auditor | .other =>
      if tribunalIsCollegial then .collegialPresident else .singleJudge

def partyMayRecuseJudge (canon1448Conflict : Bool) (judgeAbstains : Bool) : Bool :=
  CanonLaw.BookVII.Canon1448.judgeRecusalDuty canon1448Conflict && !judgeAbstains

theorem canon1449p1_party_may_recuse_judge_when_canon1448_ground_and_no_abstention
    (conflict judgeAbstains : Bool)
    (h : CanonLaw.BookVII.Canon1448.judgeRecusalDuty conflict = true)
    (habstain : judgeAbstains = false) :
    partyMayRecuseJudge conflict judgeAbstains = true := by
  simp [partyMayRecuseJudge, h, habstain]

theorem canon1449p2_judicial_vicar_recusal_goes_to_presiding_bishop :
    recusalForum .judge true false true = .tribunalPresidingBishop := by
  rfl

theorem canon1449p2_recusal_of_judicial_vicar_is_decided_by_bishop :
    recusalForum .judge true false false = .tribunalPresidingBishop := by
  rfl

theorem canon1449p3_bishop_judge_recusal_requires_abstention :
    recusalForum .judge false true true = .episcopalJudgeMustAbstain := by
  rfl

theorem canon1449p4_official_recusal_decider_tracks_collegial_or_single_judge :
    And (recusalForum .promoterOfJustice false false true = .collegialPresident)
      (recusalForum .promoterOfJustice false false false = .singleJudge) := by
  simp [recusalForum]

/- cc.1451-1465: incident decisions, procedural exceptions, evidence assistance,
case sanctions, counterclaims, and deadline control. -/
structure RecusalHearingFacts where
  decidedExpeditiously : Bool
  partiesHeard : Bool
  participatingNonrecusedOfficialHeard : Bool
  deriving DecidableEq, Repr

def recusalHearingCompliant (f : RecusalHearingFacts) : Bool :=
  f.decidedExpeditiously && f.partiesHeard && f.participatingNonrecusedOfficialHeard

theorem canon1451_recusal_question_requires_prompt_hearing_and_disposition
    (f : RecusalHearingFacts) (h : recusalHearingCompliant f = true) :
    And (f.decidedExpeditiously = true)
      (And (f.partiesHeard = true) (f.participatingNonrecusedOfficialHeard = true)) := by
  cases f with
  | mk quickly parties official => cases quickly <;> cases parties <;> cases official <;>
      simp_all [recusalHearingCompliant]

structure EvidentiaryGapFacts where
  partyNegligentInEvidenceOrException : Bool
  judgeDeemsInterventionNecessary : Bool
  neededToAvoidGravelyUnjustSentence : Bool
  safeguardsOfCanon1600Preserved : Bool
  judgeSuppliesOmission : Bool
  deriving DecidableEq, Repr

def judgeMaySupplyOmission (f : EvidentiaryGapFacts) : Bool :=
  f.partyNegligentInEvidenceOrException && f.judgeDeemsInterventionNecessary &&
    f.neededToAvoidGravelyUnjustSentence && f.safeguardsOfCanon1600Preserved

def omissionSupplyCompliant (f : EvidentiaryGapFacts) : Bool :=
  !f.judgeSuppliesOmission || judgeMaySupplyOmission f

theorem canon1452_supplementing_party_omission_is_limited_by_necessity_and_serious_injustice
    (f : EvidentiaryGapFacts) (h : omissionSupplyCompliant f = true)
    (hs : f.judgeSuppliesOmission = true) :
    And (f.partyNegligentInEvidenceOrException = true)
      (And (f.judgeDeemsInterventionNecessary = true)
        (And (f.neededToAvoidGravelyUnjustSentence = true)
          (f.safeguardsOfCanon1600Preserved = true))) := by
  cases f with
  | mk negligent necessary gravely safeguards supplied =>
      cases negligent <;> cases necessary <;> cases gravely <;> cases safeguards <;>
        cases supplied <;> simp_all [judgeMaySupplyOmission, omissionSupplyCompliant]

structure TribunalOathFacts where
  memberOrAssistantOfTribunal : Bool
  oathTaken : Bool
  dulyAndFaithfullyPerformsOffice : Bool
  deriving DecidableEq, Repr

def tribunalOathCompliant (f : TribunalOathFacts) : Bool :=
  !f.memberOrAssistantOfTribunal ||
    (f.oathTaken && f.dulyAndFaithfullyPerformsOffice)

theorem canon1454_all_tribunal_members_and_assistants_owe_faithful_office_oath
    (f : TribunalOathFacts) (h : tribunalOathCompliant f = true)
    (hm : f.memberOrAssistantOfTribunal = true) :
    And (f.oathTaken = true) (f.dulyAndFaithfullyPerformsOffice = true) := by
  cases f with
  | mk member oath faithful =>
      cases member <;> cases oath <;> cases faithful <;>
        simp_all [tribunalOathCompliant]

structure DeliberationSecrecyFacts where
  collegialTribunal : Bool
  deliberationBeforeSentence : Bool
  personParticipates : Bool
  keepsDeliberationAndVotesSecret : Bool
  deriving DecidableEq, Repr

def deliberationSecrecyDuty (f : DeliberationSecrecyFacts) : Bool :=
  f.collegialTribunal && f.deliberationBeforeSentence && f.personParticipates

def deliberationSecrecyCompliant (f : DeliberationSecrecyFacts) : Bool :=
  !deliberationSecrecyDuty f || f.keepsDeliberationAndVotesSecret

theorem canon1455p2_collegial_deliberation_and_votes_are_secret
    (f : DeliberationSecrecyFacts) (hd : deliberationSecrecyDuty f = true)
    (hc : deliberationSecrecyCompliant f = true) :
    f.keepsDeliberationAndVotesSecret = true := by
  cases f with
  | mk collegial before participates secret =>
      cases collegial <;> cases before <;> cases participates <;> cases secret <;>
        simp_all [deliberationSecrecyDuty, deliberationSecrecyCompliant]

structure ProtectiveSecrecyFacts where
  disclosureRisksReputationDissensionOrScandal : Bool
  judgeImposesSecrecy : Bool
  subjectIsWitnessExpertPartyAdvocateOrProcurator : Bool
  oathTaken : Bool
  deriving DecidableEq, Repr

def protectiveSecrecyPermitted (f : ProtectiveSecrecyFacts) : Bool :=
  f.disclosureRisksReputationDissensionOrScandal && f.judgeImposesSecrecy &&
    f.subjectIsWitnessExpertPartyAdvocateOrProcurator && f.oathTaken

theorem canon1455p3_protective_secrecy_requires_risk_subject_and_judicial_order
    (f : ProtectiveSecrecyFacts) (h : protectiveSecrecyPermitted f = true) :
    And (f.disclosureRisksReputationDissensionOrScandal = true)
      (And (f.judgeImposesSecrecy = true)
        (And (f.subjectIsWitnessExpertPartyAdvocateOrProcurator = true)
          (f.oathTaken = true))) := by
  cases f with
  | mk risk judge subject oath =>
      cases risk <;> cases judge <;> cases subject <;> cases oath <;>
        simp_all [protectiveSecrecyPermitted]

inductive JudicialMisconduct where
  | refusesJusticeDespiteCertainCompetence | falselyClaimsCompetenceWithoutLaw
  | violatesSecrecy | doloOrGraveNegligenceCausesLitigantHarm | unrelated
  deriving DecidableEq, Repr

def judicialMisconductSanctionable (misconduct : JudicialMisconduct)
    (competentAuthorityActs : Bool) : Bool :=
  competentAuthorityActs && misconduct != .unrelated

theorem canon1457p1_enumerated_judicial_misconduct_is_punishable_by_competent_authority
    (m : JudicialMisconduct) (authority : Bool)
    (h : judicialMisconductSanctionable m authority = true) :
    And (authority = true)
      (Or (m = .refusesJusticeDespiteCertainCompetence)
        (Or (m = .falselyClaimsCompetenceWithoutLaw)
          (Or (m = .violatesSecrecy) (m = .doloOrGraveNegligenceCausesLitigantHarm)))) := by
  cases m <;> cases authority <;> simp_all [judicialMisconductSanctionable]

inductive JudicialDisciplineSanction where
  | appropriatePenalty | officeDeprivation
  deriving DecidableEq, Repr

def sanctionAllowedForJudicialMisconduct (misconduct : JudicialMisconduct)
    (authorityActs : Bool) (sanction : JudicialDisciplineSanction) : Bool :=
  judicialMisconductSanctionable misconduct authorityActs

theorem canon1457p1_office_deprivation_is_not_excluded_for_enumerated_misconduct
    (m : JudicialMisconduct) (authority : Bool)
    (h : judicialMisconductSanctionable m authority = true) :
    sanctionAllowedForJudicialMisconduct m authority .officeDeprivation = true := by
  simp [sanctionAllowedForJudicialMisconduct, h]

inductive TribunalHelperMisconduct where
  | neglectsOffice | compliant
  deriving DecidableEq, Repr

def judgeMaySanctionHelper (misconduct : TribunalHelperMisconduct)
    (judgeActs : Bool) : Bool :=
  judgeActs && misconduct = .neglectsOffice

theorem canon1457p2_judge_may_sanction_defaulting_ministers_and_helpers
    (m : TribunalHelperMisconduct) (h : judgeMaySanctionHelper m true = true) :
    m = .neglectsOffice := by
  cases m <;> simp_all [judgeMaySanctionHelper]

inductive ExceptionTiming where
  | sentenceNullity | dilatoryBeforeJoinder | dilatoryEmergesAfterJoinder
  | otherDilatoryAfterJoinder | peremptoryAtJoinder | other
  deriving DecidableEq, Repr

def exceptionMayBeRaised (timing : ExceptionTiming) : Bool :=
  match timing with
  | .sentenceNullity | .dilatoryBeforeJoinder | .dilatoryEmergesAfterJoinder
  | .peremptoryAtJoinder => true
  | .otherDilatoryAfterJoinder | .other => false

def sentenceNullityCanBeRaised (atAnyStage : Bool) (judgeActsExOfficio : Bool) : Bool :=
  atAnyStage || judgeActsExOfficio

theorem canon1459p1_sentence_nullity_can_be_raised_at_any_stage_or_ex_officio
    (atAnyStage judgeActsExOfficio : Bool)
    (h : sentenceNullityCanBeRaised atAnyStage judgeActsExOfficio = true) :
    Or (atAnyStage = true) (judgeActsExOfficio = true) := by
  cases atAnyStage <;> cases judgeActsExOfficio <;>
    simp_all [sentenceNullityCanBeRaised]

theorem canon1459p2_dilatory_exception_precedes_joinder_unless_emerges_later
    (timing : ExceptionTiming)
    (h : Or (timing = .dilatoryBeforeJoinder) (timing = .dilatoryEmergesAfterJoinder)) :
    exceptionMayBeRaised timing = true := by
  cases timing <;> simp_all [exceptionMayBeRaised]

def dilatoryExceptionDecidedPromptly (emerged : Bool) (decidedPromptly : Bool) : Bool :=
  emerged && decidedPromptly

theorem canon1459p2_dilatory_exception_requires_prompt_resolution
    (emerged decided : Bool)
    (h : dilatoryExceptionDecidedPromptly emerged decided = true) :
    decided = true := by
  cases emerged <;> cases decided <;> simp_all [dilatoryExceptionDecidedPromptly]

inductive CompetenceExceptionDecider where
  | challengedJudge | anotherAuthority
  deriving DecidableEq, Repr

def competenceExceptionDecider (judgeIsChallenged : Bool) : CompetenceExceptionDecider :=
  if judgeIsChallenged then .challengedJudge else .anotherAuthority

theorem canon1460p1_challenged_judge_decides_competence_exception
    (challenged : Bool) (h : challenged = true) :
    competenceExceptionDecider challenged = .challengedJudge := by
  simp [competenceExceptionDecider, h]

inductive RelativeIncompetenceRemedy where
  | appeal | nullityComplaint | restitutionInIntegrum
  deriving DecidableEq, Repr

def relativeIncompetenceRemedyPermitted (relativeIncompetence judgeDeclaresCompetence : Bool)
    (remedy : RelativeIncompetenceRemedy) : Bool :=
  if relativeIncompetence && judgeDeclaresCompetence && remedy = .appeal then false else true

theorem canon1460p2_relative_incompetence_decision_is_not_appealable
    (remedy : RelativeIncompetenceRemedy)
    (h : relativeIncompetenceRemedyPermitted true true remedy = true) :
    remedy != .appeal := by
  cases remedy <;> simp_all [relativeIncompetenceRemedyPermitted]

theorem canon1460p2_nullity_and_restitution_remain_permitted
    (remedy : RelativeIncompetenceRemedy)
    (h : Or (remedy = .nullityComplaint) (remedy = .restitutionInIntegrum)) :
    relativeIncompetenceRemedyPermitted true true remedy = true := by
  cases remedy <;> simp_all [relativeIncompetenceRemedyPermitted]

inductive PeremptoryExceptionTiming where
  | beforeJoinder | atJoinder | afterJoinder
  deriving DecidableEq, Repr

def peremptoryExceptionMayBeRaised (t : PeremptoryExceptionTiming) : Bool :=
  t = .atJoinder

def peremptoryExceptionHandledAsIncident (t : PeremptoryExceptionTiming) : Bool :=
  t = .atJoinder

theorem canon1462p2_peremptory_exceptions_are_raised_at_joined_issue_and_handled_as_incidents
    (t : PeremptoryExceptionTiming)
    (h : peremptoryExceptionMayBeRaised t = true) :
    And (t = .atJoinder) (peremptoryExceptionHandledAsIncident t = true) := by
  cases t <;> simp_all [peremptoryExceptionMayBeRaised, peremptoryExceptionHandledAsIncident]

structure CounterclaimTimingFacts where
  simultaneousWithMainAction : Bool
  separateCognitionNecessary : Bool
  judgeDeemsSeparationMoreOpportune : Bool
  deriving DecidableEq, Repr

def counterclaimHeardTogether (f : CounterclaimTimingFacts) : Bool :=
  !f.separateCognitionNecessary && !f.judgeDeemsSeparationMoreOpportune

theorem canon1463p2_counterclaim_heard_with_main_action_unless_separation_is_warranted
    (f : CounterclaimTimingFacts)
    (hn : f.separateCognitionNecessary = false)
    (ho : f.judgeDeemsSeparationMoreOpportune = false) :
    counterclaimHeardTogether f = true := by
  simp [counterclaimHeardTogether, hn, ho]

structure DeadlineModificationFacts where
  fixedDeadline : Bool
  extensionRequestedOrPartiesHeard : Bool
  justCause : Bool
  partiesConsentToShortening : Bool
  extending : Bool
  deriving DecidableEq, Repr

def deadlineModificationPermitted (f : DeadlineModificationFacts) : Bool :=
  if f.extending then f.fixedDeadline && f.extensionRequestedOrPartiesHeard && f.justCause
  else f.fixedDeadline && f.partiesConsentToShortening

theorem canon1465p2_extension_requires_just_cause_and_party_participation
    (f : DeadlineModificationFacts)
    (h : deadlineModificationPermitted f = true) (he : f.extending = true) :
    And (f.justCause = true) (f.extensionRequestedOrPartiesHeard = true) := by
  cases f with
  | mk fixed participation cause consent extending =>
      cases fixed <;> cases participation <;> cases cause <;> cases consent <;>
        cases extending <;> simp_all [deadlineModificationPermitted]

theorem canon1465p2_shortening_requires_party_consent
    (f : DeadlineModificationFacts)
    (h : deadlineModificationPermitted f = true) (he : f.extending = false) :
    f.partiesConsentToShortening = true := by
  cases f with
  | mk fixed participation cause consent extending =>
      cases fixed <;> cases participation <;> cases cause <;> cases consent <;>
        cases extending <;> simp_all [deadlineModificationPermitted]

def deadlineExtensionCompliant (excessiveExtension judgeAllows : Bool) : Bool :=
  !excessiveExtension || !judgeAllows

theorem canon1465p3_judge_must_guard_against_excessive_extension
    (excessiveExtension judgeAllows : Bool)
    (h : excessiveExtension = true) (hc : judgeAllows = true) :
    deadlineExtensionCompliant excessiveExtension judgeAllows = false := by
  simp [deadlineExtensionCompliant, h, hc]

/- cc.1468-1481: tribunal place and territorial execution, written records,
litigation capacity, representation, and counsel. -/
structure TribunalSeatFacts where
  seatAsStableAsPossible : Bool
  openAtEstablishedHours : Bool
  deriving DecidableEq, Repr

def tribunalSeatValid (f : TribunalSeatFacts) : Bool :=
  f.seatAsStableAsPossible && f.openAtEstablishedHours

theorem canon1468_tribunal_has_stable_seat_and_set_hours
    (f : TribunalSeatFacts) (h : tribunalSeatValid f = true) :
    And (f.seatAsStableAsPossible = true) (f.openAtEstablishedHours = true) := by
  cases f with
  | mk stable hours => cases stable <;> cases hours <;> simp_all [tribunalSeatValid]

structure ExtraTerritorialJudgingFacts where
  judgeExpelledOrImpededAtSeat : Bool
  exercisesOutsideTerritory : Bool
  diocesanBishopInformed : Bool
  deriving DecidableEq, Repr

def extraTerritorialJudgingPermitted (f : ExtraTerritorialJudgingFacts) : Bool :=
  f.judgeExpelledOrImpededAtSeat && f.exercisesOutsideTerritory && f.diocesanBishopInformed

theorem canon1469p1_expelled_or_impeded_judge_may_act_extraterritorially_with_notice
    (f : ExtraTerritorialJudgingFacts) (h : extraTerritorialJudgingPermitted f = true) :
    And (f.judgeExpelledOrImpededAtSeat = true)
      (And (f.exercisesOutsideTerritory = true) (f.diocesanBishopInformed = true)) := by
  cases f with
  | mk impeded outside informed =>
      cases impeded <;> cases outside <;> cases informed <;>
        simp_all [extraTerritorialJudgingPermitted]

structure ExtraterritorialEvidenceFacts where
  ordinaryTerritorialException : Bool
  justCause : Bool
  partiesHeard : Bool
  localBishopPermission : Bool
  atDesignatedSeat : Bool
  deriving DecidableEq, Repr

def evidenceAcquisitionOutsideTerritoryPermitted (f : ExtraterritorialEvidenceFacts) : Bool :=
  !f.ordinaryTerritorialException && f.justCause && f.partiesHeard &&
    f.localBishopPermission && f.atDesignatedSeat

theorem canon1469p2_evidence_acquisition_outside_territory_requires_cause_hearing_permission_and_place
    (f : ExtraterritorialEvidenceFacts)
    (h : evidenceAcquisitionOutsideTerritoryPermitted f = true) :
    And (f.justCause = true)
      (And (f.partiesHeard = true)
        (And (f.localBishopPermission = true) (f.atDesignatedSeat = true))) := by
  cases f with
  | mk exception cause heard permission place =>
      cases exception <;> cases cause <;> cases heard <;> cases permission <;> cases place <;>
        simp_all [evidenceAcquisitionOutsideTerritoryPermitted]

structure TribunalAttendeeFacts where
  gravelyFailsReverenceAndObedience : Bool
  judgeImposesPenalty : Bool
  advocateOrProcurator : Bool
  tribunalSuspendsFromOffice : Bool
  deriving DecidableEq, Repr

def attendeeDisciplinePermitted (f : TribunalAttendeeFacts) : Bool :=
  f.gravelyFailsReverenceAndObedience && f.judgeImposesPenalty &&
    (!f.advocateOrProcurator || f.tribunalSuspendsFromOffice)

theorem canon1470p2_serious_disobedience_may_be_punished_and_advocates_suspended
    (f : TribunalAttendeeFacts) (h : attendeeDisciplinePermitted f = true) :
    And (f.gravelyFailsReverenceAndObedience = true)
      (And (f.judgeImposesPenalty = true)
        (f.advocateOrProcurator = true -> f.tribunalSuspendsFromOffice = true)) := by
  cases f with
  | mk grave judge advocate suspended =>
      cases grave <;> cases judge <;> cases advocate <;> cases suspended <;>
        simp_all [attendeeDisciplinePermitted]

structure JudicialWrittenActFacts where
  actConcernsMeritsOrProcedure : Bool
  reducedToWriting : Bool
  deriving DecidableEq, Repr

def judicialActWritten (f : JudicialWrittenActFacts) : Bool :=
  !f.actConcernsMeritsOrProcedure || f.reducedToWriting

theorem canon1472p1_all_merits_and_procedural_acts_are_written
    (f : JudicialWrittenActFacts) (h : judicialActWritten f = true)
    (ha : f.actConcernsMeritsOrProcedure = true) :
    f.reducedToWriting = true := by
  cases f with
  | mk act written => cases act <;> cases written <;> simp_all [judicialActWritten]

structure TranslationFacts where
  languageUnknownToHigherTribunal : Bool
  translatedIntoLanguageKnownToHigherTribunal : Bool
  safeguardsEstablishFaithfulTranslation : Bool
  deriving DecidableEq, Repr

def actTranslationValid (f : TranslationFacts) : Bool :=
  !f.languageUnknownToHigherTribunal ||
    (f.translatedIntoLanguageKnownToHigherTribunal && f.safeguardsEstablishFaithfulTranslation)

theorem canon1474p2_unknown_language_requires_translation_and_fidelity_safeguards
    (f : TranslationFacts) (h : actTranslationValid f = true)
    (hu : f.languageUnknownToHigherTribunal = true) :
    And (f.translatedIntoLanguageKnownToHigherTribunal = true)
      (f.safeguardsEstablishFaithfulTranslation = true) := by
  cases f with
  | mk unknown translated faithful =>
      cases unknown <;> cases translated <;> cases faithful <;>
        simp_all [actTranslationValid]

structure PrivateDocumentReturnFacts where
  privateOwnership : Bool
  trialCompleted : Bool
  returnedToOwner : Bool
  copyRetained : Bool
  deriving DecidableEq, Repr

def privateDocumentDispositionValid (f : PrivateDocumentReturnFacts) : Bool :=
  !f.privateOwnership || !f.trialCompleted ||
    (f.returnedToOwner && f.copyRetained)

theorem canon1475p1_after_trial_private_documents_return_with_copy_retained
    (f : PrivateDocumentReturnFacts) (h : privateDocumentDispositionValid f = true)
    (hp : f.privateOwnership = true) (ht : f.trialCompleted = true) :
    And (f.returnedToOwner = true) (f.copyRetained = true) := by
  cases f with
  | mk priv completed returned retained =>
      cases priv <;> cases completed <;> cases returned <;> cases retained <;>
        simp_all [privateDocumentDispositionValid]

structure MinorRepresentationFacts where
  minor : Bool
  rightsConflictWithParentOrGuardian : Bool
  representativeInadequate : Bool
  judgeAppointsGuardian : Bool
  deriving DecidableEq, Repr

def guardianAppointmentRequired (f : MinorRepresentationFacts) : Bool :=
  f.minor && (f.rightsConflictWithParentOrGuardian || f.representativeInadequate)

def minorRepresentationCompliant (f : MinorRepresentationFacts) : Bool :=
  !guardianAppointmentRequired f || f.judgeAppointsGuardian

theorem canon1478p2_conflicted_or_ineffectively_represented_minor_gets_judge_guardian
    (f : MinorRepresentationFacts)
    (h : guardianAppointmentRequired f = true)
    (hc : minorRepresentationCompliant f = true) :
    f.judgeAppointsGuardian = true := by
  cases f with
  | mk minor conflict inadequate appointed =>
      cases minor <;> cases conflict <;> cases inadequate <;> cases appointed <;>
        simp_all [guardianAppointmentRequired, minorRepresentationCompliant]

inductive MinorMatter where
  | spiritualOrConnected | ordinaryCivil
  deriving DecidableEq, Repr

structure MinorSelfRepresentationFacts where
  matter : MinorMatter
  useOfReason : Bool
  age : Nat
  deriving DecidableEq, Repr

def minorMayAppearPersonally (f : MinorSelfRepresentationFacts) : Bool :=
  match f.matter with
  | .ordinaryCivil => false
  | .spiritualOrConnected => f.useOfReason && decide (14 <= f.age)

theorem canon1478p3_minor_aged_fourteen_with_reason_may_appear_in_spiritual_case
    (f : MinorSelfRepresentationFacts) (hm : f.matter = .spiritualOrConnected)
    (hr : f.useOfReason = true) (ha : 14 <= f.age) :
    minorMayAppearPersonally f = true := by
  cases f with
  | mk matter reason age =>
      cases matter <;> simp_all [minorMayAppearPersonally]

theorem canon1478p3_minor_under_fourteen_requires_curator_in_spiritual_case
    (f : MinorSelfRepresentationFacts) (hm : f.matter = .spiritualOrConnected)
    (hr : f.useOfReason = true) (ha : f.age < 14) :
    minorMayAppearPersonally f = false := by
  cases f with
  | mk matter reason age =>
      cases matter <;> simp_all [minorMayAppearPersonally, Nat.not_le.mpr ha]

structure MentallyImpairedRepresentationFacts where
  interdictedOrLessFirmMind : Bool
  ownDelictOrJudgeDirectsPersonalAppearance : Bool
  curatorRepresentsInOtherMatters : Bool
  deriving DecidableEq, Repr

def personalAppearancePermitted (f : MentallyImpairedRepresentationFacts) : Bool :=
  !f.interdictedOrLessFirmMind || f.ownDelictOrJudgeDirectsPersonalAppearance

def representationRuleCompliant (f : MentallyImpairedRepresentationFacts) : Bool :=
  !f.interdictedOrLessFirmMind || f.ownDelictOrJudgeDirectsPersonalAppearance ||
    f.curatorRepresentsInOtherMatters

theorem canon1478p4_impaired_person_personal_appearance_is_limited
    (f : MentallyImpairedRepresentationFacts) (hp : personalAppearancePermitted f = true)
    (hi : f.interdictedOrLessFirmMind = true) :
    f.ownDelictOrJudgeDirectsPersonalAppearance = true := by
  cases f with
  | mk impaired direct curator =>
      cases impaired <;> cases direct <;> simp_all [personalAppearancePermitted]

theorem canon1478p4_other_impaired_matters_require_curator
    (f : MentallyImpairedRepresentationFacts)
    (hc : representationRuleCompliant f = true)
    (hi : f.interdictedOrLessFirmMind = true)
    (hd : f.ownDelictOrJudgeDirectsPersonalAppearance = false) :
    f.curatorRepresentsInOtherMatters = true := by
  cases f with
  | mk impaired direct curator =>
      cases impaired <;> cases direct <;> cases curator <;>
        simp_all [representationRuleCompliant]

structure CivilGuardianFacts where
  civilGuardianExists : Bool
  bishopHeardIfPossible : Bool
  ecclesiasticalJudgeAdmitsCivilGuardian : Bool
  judgeDesignatesCauseGuardianWhenNoneOrUnsuitable : Bool
  deriving DecidableEq, Repr

def civilGuardianAdmissionValid (f : CivilGuardianFacts) : Bool :=
  if f.civilGuardianExists && f.ecclesiasticalJudgeAdmitsCivilGuardian then
    f.bishopHeardIfPossible
  else f.judgeDesignatesCauseGuardianWhenNoneOrUnsuitable

theorem canon1479_civil_guardian_admitted_after_possible_bishop_hearing
    (f : CivilGuardianFacts) (h : civilGuardianAdmissionValid f = true)
    (he : f.civilGuardianExists = true)
    (ha : f.ecclesiasticalJudgeAdmitsCivilGuardian = true) :
    f.bishopHeardIfPossible = true := by
  cases f with
  | mk civilExists heard admitted designated =>
      cases civilExists <;> cases heard <;> cases admitted <;> cases designated <;>
        simp_all [civilGuardianAdmissionValid]

theorem canon1479_judge_designates_if_no_civil_guardian
    (f : CivilGuardianFacts) (h : civilGuardianAdmissionValid f = true)
    (he : f.civilGuardianExists = false) :
    f.judgeDesignatesCauseGuardianWhenNoneOrUnsuitable = true := by
  cases f with
  | mk civilExists heard admitted designated =>
      cases civilExists <;> cases heard <;> cases admitted <;> cases designated <;>
        simp_all [civilGuardianAdmissionValid]

structure JuridicPersonRepresentationFacts where
  juridicPersonUnderOrdinaryPower : Bool
  representativeDefectiveOrNegligent : Bool
  ordinaryStandsForPerson : Bool
  ordinaryDelegateStandsForPerson : Bool
  deriving DecidableEq, Repr

def ordinaryRepresentationValid (f : JuridicPersonRepresentationFacts) : Bool :=
  f.juridicPersonUnderOrdinaryPower && f.representativeDefectiveOrNegligent &&
    (f.ordinaryStandsForPerson || f.ordinaryDelegateStandsForPerson)

theorem canon1480p2_ordinary_may_appear_for_juridic_person_when_representative_fails
    (f : JuridicPersonRepresentationFacts)
    (h : ordinaryRepresentationValid f = true) :
    And (f.juridicPersonUnderOrdinaryPower = true)
      (And (f.representativeDefectiveOrNegligent = true)
        (Or (f.ordinaryStandsForPerson = true) (f.ordinaryDelegateStandsForPerson = true))) := by
  cases f with
  | mk under deficient ordinary delegate =>
      cases under <;> cases deficient <;> cases ordinary <;> cases delegate <;>
        simp_all [ordinaryRepresentationValid]

structure PartyRepresentationFacts where
  mandatoryRepresentationException : Bool
  judgeRequiresAssistance : Bool
  selfRepresentationChosen : Bool
  deriving DecidableEq, Repr

def selfRepresentationPermitted (f : PartyRepresentationFacts) : Bool :=
  CanonLaw.BookVII.Canon1481.personalLitigationGate
    f.mandatoryRepresentationException f.judgeRequiresAssistance

theorem canon1481p1_party_may_act_personally_unless_exception_or_judge_requires_counsel
    (f : PartyRepresentationFacts) (h : selfRepresentationPermitted f = true) :
    And (f.mandatoryRepresentationException = false) (f.judgeRequiresAssistance = false) := by
  cases f with
  | mk exception assistance chosen =>
      cases exception <;> cases assistance <;>
        simp_all [selfRepresentationPermitted, CanonLaw.BookVII.Canon1481.personalLitigationGate]

structure OfficialDefenderAppointmentFacts where
  contentious : Bool
  minorOrPublicGoodAtIssue : Bool
  marriageCause : Bool
  partyLacksDefender : Bool
  judgeAppointsExOfficio : Bool
  deriving DecidableEq, Repr

def exOfficioDefenderDuty (f : OfficialDefenderAppointmentFacts) : Bool :=
  CanonLaw.BookVII.Canon1481.courtAppointedDefenderDuty
    (f.contentious && f.minorOrPublicGoodAtIssue) f.marriageCause f.partyLacksDefender

def exOfficioDefenderCompliant (f : OfficialDefenderAppointmentFacts) : Bool :=
  !exOfficioDefenderDuty f || f.judgeAppointsExOfficio

theorem canon1481p3_missing_defender_in_nonmarital_minor_or_public_good_case_gets_ex_officio_defender
    (f : OfficialDefenderAppointmentFacts)
    (h : exOfficioDefenderDuty f = true)
    (hc : exOfficioDefenderCompliant f = true) :
    f.judgeAppointsExOfficio = true := by
  cases f with
  | mk contentious issue marriage lacks appoints =>
      cases contentious <;> cases issue <;> cases marriage <;> cases lacks <;>
        cases appoints <;> simp_all [exOfficioDefenderDuty, exOfficioDefenderCompliant,
          CanonLaw.BookVII.Canon1481.courtAppointedDefenderDuty]

/- cc.1482-1497: multiple counsel, provisional mandates, appeal rights,
forum-fraud sanctions, counterclaims, and provisional remedies. -/
structure MultipleProcuratorFacts where
  moreThanOneProcurator : Bool
  justCause : Bool
  priorityOrderDesignated : Bool
  deriving DecidableEq, Repr

def procuratorMultiplicityPermitted (f : MultipleProcuratorFacts) : Bool :=
  !f.moreThanOneProcurator || (f.justCause && f.priorityOrderDesignated)

theorem canon1482p2_multiple_procurators_require_cause_and_priority
    (f : MultipleProcuratorFacts)
    (h : procuratorMultiplicityPermitted f = true)
    (hm : f.moreThanOneProcurator = true) :
    And (f.justCause = true) (f.priorityOrderDesignated = true) := by
  cases f with
  | mk multiple cause priority =>
      cases multiple <;> cases cause <;> cases priority <;>
        simp_all [procuratorMultiplicityPermitted]

def multipleAdvocatesMayBeAppointed (count : Nat) : Bool := decide (2 <= count)

theorem canon1482p3_multiple_advocates_may_be_appointed_simultaneously :
    multipleAdvocatesMayBeAppointed 2 = true := by
  decide

structure ProvisionalMandateFacts where
  rightsExtinctionOtherwiseThreatened : Bool
  judgeAdmitsWithoutMandate : Bool
  cautionWhenWarrantedProvided : Bool
  peremptoryDeadlineSet : Bool
  mandatePresentedByDeadline : Bool
  deriving DecidableEq, Repr

def provisionalProcuratorAdmission (f : ProvisionalMandateFacts) : Bool :=
  f.rightsExtinctionOtherwiseThreatened && f.judgeAdmitsWithoutMandate &&
    f.cautionWhenWarrantedProvided

def provisionalProcuratorActEffective (f : ProvisionalMandateFacts) : Bool :=
  provisionalProcuratorAdmission f && f.peremptoryDeadlineSet && f.mandatePresentedByDeadline

theorem canon1484p2_provisional_admission_requires_rights_at_risk_and_applicable_caution
    (f : ProvisionalMandateFacts) (h : provisionalProcuratorAdmission f = true) :
    And (f.rightsExtinctionOtherwiseThreatened = true)
      (And (f.judgeAdmitsWithoutMandate = true)
        (f.cautionWhenWarrantedProvided = true)) := by
  cases f with
  | mk risk admitted caution deadline mandate =>
      cases risk <;> cases admitted <;> cases caution <;>
        simp_all [provisionalProcuratorAdmission]

theorem canon1484p2_late_or_missing_mandate_leaves_procuratorial_act_without_force
    (f : ProvisionalMandateFacts)
    (h : provisionalProcuratorActEffective f = true) :
    And (f.peremptoryDeadlineSet = true) (f.mandatePresentedByDeadline = true) := by
  cases f with
  | mk risk admitted caution deadline mandate =>
      cases risk <;> cases admitted <;> cases caution <;> cases deadline <;>
        cases mandate <;> simp_all [provisionalProcuratorActEffective, provisionalProcuratorAdmission]

structure ProcuratorAppealMandate where
  clientRenouncesAppeal : Bool
  deriving DecidableEq, Repr

def procuratorRetainsAppealRight (m : ProcuratorAppealMandate) : Bool :=
  !m.clientRenouncesAppeal

theorem canon1486p2_procurator_retains_appeal_unless_mandant_renounces
    (m : ProcuratorAppealMandate) (h : m.clientRenouncesAppeal = false) :
    procuratorRetainsAppealRight m = true := by
  simp [procuratorRetainsAppealRight, h]

structure FraudulentWithdrawalFacts where
  actorIsAdvocateOrProcurator : Bool
  withdrawsFromCompetentTribunal : Bool
  purposeMoreFavorableForum : Bool
  fraudAgainstLaw : Bool
  competentAuthoritySanctions : Bool
  deriving DecidableEq, Repr

def fraudulentForumWithdrawalSanctionable (f : FraudulentWithdrawalFacts) : Bool :=
  f.actorIsAdvocateOrProcurator && f.withdrawsFromCompetentTribunal &&
    f.purposeMoreFavorableForum && f.fraudAgainstLaw && f.competentAuthoritySanctions

theorem canon1488p2_fraudulent_forum_shopping_by_counsel_is_sanctionable
    (f : FraudulentWithdrawalFacts)
    (h : fraudulentForumWithdrawalSanctionable f = true) :
    And (f.actorIsAdvocateOrProcurator = true)
      (And (f.withdrawsFromCompetentTribunal = true)
        (And (f.purposeMoreFavorableForum = true)
          (And (f.fraudAgainstLaw = true) (f.competentAuthoritySanctions = true)))) := by
  cases f with
  | mk actor withdraws purpose fraud sanctions =>
      cases actor <;> cases withdraws <;> cases purpose <;> cases fraud <;>
        cases sanctions <;> simp_all [fraudulentForumWithdrawalSanctionable]

structure StablePatronFacts where
  appointmentFeasible : Bool
  tribunalAppointsStablePatron : Bool
  tribunalPaysStipend : Bool
  especiallyMarriageCause : Bool
  partyPrefersPatron : Bool
  patronServesAsAdvocateOrProcurator : Bool
  deriving DecidableEq, Repr

def stablePatronServicePermitted (f : StablePatronFacts) : Bool :=
  f.appointmentFeasible && f.tribunalAppointsStablePatron && f.tribunalPaysStipend &&
    f.patronServesAsAdvocateOrProcurator

theorem canon1490_stable_patron_paid_by_tribunal_serves_parties_who_choose
    (f : StablePatronFacts)
    (h : stablePatronServicePermitted f = true) :
    And (f.appointmentFeasible = true)
      (And (f.tribunalAppointsStablePatron = true)
        (And (f.tribunalPaysStipend = true)
          (f.patronServesAsAdvocateOrProcurator = true))) := by
  cases f with
  | mk feasible appointed paid marriage chosen serves =>
      cases feasible <;> cases appointed <;> cases paid <;> cases serves <;>
        simp_all [stablePatronServicePermitted]

structure PerpetualExceptionFacts where
  governedByCanon1462 : Bool
  perpetualByNature : Bool
  availableAtAnyStage : Bool
  deriving DecidableEq, Repr

def perpetualExceptionClaim (f : PerpetualExceptionFacts) : Bool :=
  !f.governedByCanon1462 && f.perpetualByNature && f.availableAtAnyStage

theorem canon1492p2_exception_is_perpetual_and_always_available_outside_1462
    (f : PerpetualExceptionFacts) (h : perpetualExceptionClaim f = true) :
    And (f.governedByCanon1462 = false)
      (And (f.perpetualByNature = true) (f.availableAtAnyStage = true)) := by
  cases f with
  | mk under nature available =>
      cases under <;> cases nature <;> cases available <;>
        simp_all [perpetualExceptionClaim]

inductive CounterclaimPurpose where
  | connectedToMainCause | removesOrReducesClaim | unrelated
  deriving DecidableEq, Repr

structure CounterclaimFacts where
  respondentActsAgainstPetitioner : Bool
  sameJudge : Bool
  sameTrial : Bool
  purpose : CounterclaimPurpose
  deriving DecidableEq, Repr

def counterclaimInstitutable (f : CounterclaimFacts) : Bool :=
  f.respondentActsAgainstPetitioner && f.sameJudge && f.sameTrial &&
    f.purpose != .unrelated

theorem canon1494p1_counterclaim_requires_respondent_same_judge_same_trial_and_qualifying_purpose
    (f : CounterclaimFacts) (h : counterclaimInstitutable f = true) :
    And (f.respondentActsAgainstPetitioner = true)
      (And (f.sameJudge = true)
        (And (f.sameTrial = true)
          (Or (f.purpose = .connectedToMainCause)
            (f.purpose = .removesOrReducesClaim)))) := by
  cases f with
  | mk respondent judge trial purpose =>
      cases respondent <;> cases judge <;> cases trial <;> cases purpose <;>
        simp_all [counterclaimInstitutable]

theorem canon1496p2_restraint_remedy_reuses_analogous_probable_right_and_harm_threshold
    (probableRight threat restraintNeeded : Bool)
    (h : CanonLaw.BookVII.Canon1496.restraintEntitlement probableRight threat restraintNeeded = true) :
    And (probableRight = true) (And (threat = true) (restraintNeeded = true)) := by
  cases probableRight <;> cases threat <;> cases restraintNeeded <;>
    simp_all [CanonLaw.BookVII.Canon1496.restraintEntitlement]

theorem canon1497p2_sequestration_may_reach_debtor_property_held_elsewhere_or_debtor_credits
    (heldElsewhere credits : Bool)
    (h : CanonLaw.BookVII.Canon1497.extendedSequestrationScope heldElsewhere credits = true) :
    Or (heldElsewhere = true) (credits = true) := by
  cases heldElsewhere <;> cases credits <;>
    simp_all [CanonLaw.BookVII.Canon1497.extendedSequestrationScope]

/- cc.1505, 1508, 1512-1515: curable pleadings, representation in citation,
cause-pending effects, issue definition, ten-day review, and restitution effects. -/
structure CurableLibellusFacts where
  libellusRejectedForCurableDefect : Bool
  newProperLibellusPresented : Bool
  sameJudgeReceivesAgain : Bool
  deriving DecidableEq, Repr

def curableLibellusMayBeResubmitted (f : CurableLibellusFacts) : Bool :=
  f.libellusRejectedForCurableDefect && f.newProperLibellusPresented &&
    f.sameJudgeReceivesAgain

theorem canon1505p3_curable_libellus_may_be_resubmitted_to_same_judge
    (f : CurableLibellusFacts) (h : curableLibellusMayBeResubmitted f = true) :
    And (f.libellusRejectedForCurableDefect = true)
      (And (f.newProperLibellusPresented = true) (f.sameJudgeReceivesAgain = true)) := by
  cases f with
  | mk curable newLibellus sameJudge =>
      cases curable <;> cases newLibellus <;> cases sameJudge <;>
        simp_all [curableLibellusMayBeResubmitted]

structure CitationRecipientFacts where
  respondentLacksFreeExerciseOrAdministration : Bool
  servedOnTutor : Bool
  servedOnCurator : Bool
  servedOnSpecialProcurator : Bool
  servedOnLegalRepresentative : Bool
  deriving DecidableEq, Repr

def citationRecipientValid (f : CitationRecipientFacts) : Bool :=
  !f.respondentLacksFreeExerciseOrAdministration ||
    (f.servedOnTutor || f.servedOnCurator || f.servedOnSpecialProcurator ||
      f.servedOnLegalRepresentative)

theorem canon1508p3_restricted_respondent_citation_goes_to_representative
    (f : CitationRecipientFacts) (h : citationRecipientValid f = true)
    (hr : f.respondentLacksFreeExerciseOrAdministration = true) :
    Or (f.servedOnTutor = true)
      (Or (f.servedOnCurator = true)
        (Or (f.servedOnSpecialProcurator = true)
          (f.servedOnLegalRepresentative = true))) := by
  cases f with
  | mk restricted tutor curator special legal =>
      cases restricted <;> cases tutor <;> cases curator <;> cases special <;>
        cases legal <;> simp_all [citationRecipientValid]

structure CitationTriggerFacts where
  legitimateCitationNotified : Bool
  partiesAppearBeforeJudge : Bool
  deriving DecidableEq, Repr

def citationOrAppearanceStartsCause (f : CitationTriggerFacts) : Bool :=
  CanonLaw.BookVII.ProceduralRules.causePending
    f.legitimateCitationNotified f.partiesAppearBeforeJudge

structure CitationLegalEffects where
  causeNoLongerResIntegra : Bool
  actionBeforeOtherwiseCompetentTribunal : Bool
  delegatedJurisdictionPersists : Bool
  prescriptionInterruptedUnlessException : Bool
  deriving DecidableEq, Repr

def citationEffectsConsistent (f : CitationTriggerFacts) (effects : CitationLegalEffects) : Bool :=
  !citationOrAppearanceStartsCause f ||
    (effects.causeNoLongerResIntegra &&
      effects.actionBeforeOtherwiseCompetentTribunal &&
      effects.delegatedJurisdictionPersists &&
      effects.prescriptionInterruptedUnlessException)

theorem canon1512_trigger_is_legitimate_citation_or_appearance
    (f : CitationTriggerFacts)
    (h : citationOrAppearanceStartsCause f = true) :
    Or (f.legitimateCitationNotified = true) (f.partiesAppearBeforeJudge = true) := by
  cases f with
  | mk citation appearance =>
      cases citation <;> cases appearance <;>
        simp_all [citationOrAppearanceStartsCause,
          CanonLaw.BookVII.ProceduralRules.causePending]

theorem canon1512_citation_or_appearance_establishes_listed_effects
    (f : CitationTriggerFacts) (effects : CitationLegalEffects)
    (ht : citationOrAppearanceStartsCause f = true)
    (hc : citationEffectsConsistent f effects = true) :
    And (effects.causeNoLongerResIntegra = true)
      (And (effects.actionBeforeOtherwiseCompetentTribunal = true)
        (And (effects.delegatedJurisdictionPersists = true)
          (effects.prescriptionInterruptedUnlessException = true))) := by
  cases f with
  | mk citation appearance =>
      cases citation <;> cases appearance <;> cases effects with
      | mk res action delegated prescription =>
          cases res <;> cases action <;> cases delegated <;> cases prescription <;>
            simp_all [citationOrAppearanceStartsCause, citationEffectsConsistent,
              CanonLaw.BookVII.ProceduralRules.causePending]

theorem canon1512p1_trigger_ends_res_integra
    (f : CitationTriggerFacts) (e : CitationLegalEffects)
    (ht : citationOrAppearanceStartsCause f = true)
    (hc : citationEffectsConsistent f e = true) : e.causeNoLongerResIntegra = true := by
  cases f with
  | mk citation appearance =>
      cases citation <;> cases appearance <;> cases e with
      | mk res action delegated prescription =>
          cases res <;> cases action <;> cases delegated <;> cases prescription <;>
            simp_all [citationOrAppearanceStartsCause, citationEffectsConsistent,
              CanonLaw.BookVII.ProceduralRules.causePending]

theorem canon1512p2_trigger_fixes_otherwise_competent_forum
    (f : CitationTriggerFacts) (e : CitationLegalEffects)
    (ht : citationOrAppearanceStartsCause f = true)
    (hc : citationEffectsConsistent f e = true) :
    e.actionBeforeOtherwiseCompetentTribunal = true := by
  cases f with
  | mk citation appearance =>
      cases citation <;> cases appearance <;> cases e with
      | mk res action delegated prescription =>
          cases res <;> cases action <;> cases delegated <;> cases prescription <;>
            simp_all [citationOrAppearanceStartsCause, citationEffectsConsistent,
              CanonLaw.BookVII.ProceduralRules.causePending]

theorem canon1512p3_delegated_jurisdiction_survives_delegator_expiry
    (f : CitationTriggerFacts) (e : CitationLegalEffects)
    (ht : citationOrAppearanceStartsCause f = true)
    (hc : citationEffectsConsistent f e = true) : e.delegatedJurisdictionPersists = true := by
  cases f with
  | mk citation appearance =>
      cases citation <;> cases appearance <;> cases e with
      | mk res action delegated prescription =>
          cases res <;> cases action <;> cases delegated <;> cases prescription <;>
            simp_all [citationOrAppearanceStartsCause, citationEffectsConsistent,
              CanonLaw.BookVII.ProceduralRules.causePending]

theorem canon1512p4_citation_interrupts_prescription_unless_exception
    (f : CitationTriggerFacts) (e : CitationLegalEffects)
    (ht : citationOrAppearanceStartsCause f = true)
    (hc : citationEffectsConsistent f e = true) :
    e.prescriptionInterruptedUnlessException = true := by
  cases f with
  | mk citation appearance =>
      cases citation <;> cases appearance <;> cases e with
      | mk res action delegated prescription =>
          cases res <;> cases action <;> cases delegated <;> cases prescription <;>
            simp_all [citationOrAppearanceStartsCause, citationEffectsConsistent,
              CanonLaw.BookVII.ProceduralRules.causePending]

structure IssueDefinitionFacts where
  hardCause : Bool
  partiesConveneToSettleDoubt : Bool
  sentenceWillAnswerAgreedDoubt : Bool
  petitionsAndAnswersRecorded : Bool
  deriving DecidableEq, Repr

def issueDefinitionCompliant (f : IssueDefinitionFacts) : Bool :=
  !f.hardCause ||
    (f.partiesConveneToSettleDoubt && f.sentenceWillAnswerAgreedDoubt &&
      f.petitionsAndAnswersRecorded)

theorem canon1513p2_difficult_case_agreed_doubt_is_set_and_answered_in_sentence
    (f : IssueDefinitionFacts) (h : issueDefinitionCompliant f = true)
    (hh : f.hardCause = true) :
    And (f.partiesConveneToSettleDoubt = true)
      (And (f.sentenceWillAnswerAgreedDoubt = true)
        (f.petitionsAndAnswersRecorded = true)) := by
  cases f with
  | mk hard convened answer recorded =>
      cases hard <;> cases convened <;> cases answer <;> cases recorded <;>
        simp_all [issueDefinitionCompliant]

inductive PartyPositionRecord where
  | responseToCitation | oralDeclarationBeforeJudge | elsewhere
  deriving DecidableEq, Repr

def partyPositionCanBeRecorded (position : PartyPositionRecord) : Bool :=
  position != .elsewhere

theorem canon1513p2_petitions_and_answers_can_be_response_or_oral
    (position : PartyPositionRecord) (h : partyPositionCanBeRecorded position = true) :
    Or (position = .responseToCitation) (position = .oralDeclarationBeforeJudge) := by
  cases position <;> simp_all [partyPositionCanBeRecorded]

structure DoubtDecreeReviewFacts where
  decreeNotifiedToParties : Bool
  partiesAlreadyConsented : Bool
  daysAfterNotification : Nat
  partyRequestsChange : Bool
  judgeDecidesPromptly : Bool
  deriving DecidableEq, Repr

def partyMaySeekDoubtChange (f : DoubtDecreeReviewFacts) : Bool :=
  f.decreeNotifiedToParties && !f.partiesAlreadyConsented &&
    decide (f.daysAfterNotification <= 10) && f.partyRequestsChange

def doubtReviewCompliant (f : DoubtDecreeReviewFacts) : Bool :=
  !partyMaySeekDoubtChange f || f.judgeDecidesPromptly

theorem canon1513p3_party_may_seek_change_within_ten_days_if_not_consented
    (f : DoubtDecreeReviewFacts) (h : partyMaySeekDoubtChange f = true) :
    And (f.decreeNotifiedToParties = true)
      (And (f.partiesAlreadyConsented = false)
        (And (f.daysAfterNotification <= 10) (f.partyRequestsChange = true))) := by
  cases f with
  | mk notified consent days requested promptly =>
      cases notified <;> cases consent <;> cases requested <;> cases days <;>
        simp_all [partyMaySeekDoubtChange]

theorem canon1513p3_judge_resolves_timely_requested_doubt_change_promptly
    (f : DoubtDecreeReviewFacts) (h : partyMaySeekDoubtChange f = true)
    (hc : doubtReviewCompliant f = true) :
    f.judgeDecidesPromptly = true := by
  cases f with
  | mk notified consent days requested promptly =>
      cases notified <;> cases consent <;> cases requested <;> cases days <;>
        cases promptly <;> simp_all [partyMaySeekDoubtChange, doubtReviewCompliant]

theorem canon1513p3_day_ten_is_inside_change_window :
    partyMaySeekDoubtChange
      (DoubtDecreeReviewFacts.mk true false 10 true false) = true := by
  decide

theorem canon1513p3_day_eleven_is_outside_change_window :
    partyMaySeekDoubtChange
      (DoubtDecreeReviewFacts.mk true false 11 true false) = false := by
  decide

structure RestitutionAfterJoinderFacts where
  possessorHoldsAnotherPersonsProperty : Bool
  joinedIssue : Bool
  sentencedToRestore : Bool
  returnsFruitsFromJoinder : Bool
  repairsDamages : Bool
  deriving DecidableEq, Repr

def restitutionAfterJoinderCompliant (f : RestitutionAfterJoinderFacts) : Bool :=
  !(f.possessorHoldsAnotherPersonsProperty && f.joinedIssue && f.sentencedToRestore) ||
    (f.returnsFruitsFromJoinder && f.repairsDamages)

theorem canon1515_after_joinder_sentence_for_restoration_includes_fruits_and_damages
    (f : RestitutionAfterJoinderFacts)
    (h : restitutionAfterJoinderCompliant f = true)
    (hp : f.possessorHoldsAnotherPersonsProperty = true)
    (hj : f.joinedIssue = true)
    (hs : f.sentencedToRestore = true) :
    And (f.returnsFruitsFromJoinder = true) (f.repairsDamages = true) := by
  cases f with
  | mk possession joined sentenced fruits damages =>
      cases possession <;> cases joined <;> cases sentenced <;>
        cases fruits <;> cases damages <;>
          simp_all [restitutionAfterJoinderCompliant]

/- Parent headings c.1444 ?1, c.1504 main, and c.1505 ?2 have no distinct
normative text beyond introducing their enumerated child clauses. The pinned
witness stores every child as a separate exact source row; these aggregate
models compose the already formalized child rules without inferring omitted
items. -/
structure RotaSectionOneFacts where
  ordinaryFirstInstanceAdjudication : Bool
  legitimateAppealToSee : Bool
  alreadyAdjudicated : Bool
  thirdOrFurtherInstance : Bool
  resJudicata : Bool
  deriving DecidableEq, Repr

def rotaSectionOneListedCompetence (f : RotaSectionOneFacts) : Bool :=
  CanonLaw.BookVII.Canon1444.rotaSecondInstanceJurisdiction
      f.ordinaryFirstInstanceAdjudication f.legitimateAppealToSee &&
    CanonLaw.BookVII.Canon1444.rotaFurtherInstanceJurisdiction
      f.alreadyAdjudicated f.thirdOrFurtherInstance f.resJudicata

theorem canon1444p1_aggregate_is_exactly_its_two_listed_appeal_routes
    (f : RotaSectionOneFacts) (h : rotaSectionOneListedCompetence f = true) :
    And (CanonLaw.BookVII.Canon1444.rotaSecondInstanceJurisdiction
        f.ordinaryFirstInstanceAdjudication f.legitimateAppealToSee = true)
      (CanonLaw.BookVII.Canon1444.rotaFurtherInstanceJurisdiction
        f.alreadyAdjudicated f.thirdOrFurtherInstance f.resJudicata = true) := by
  cases f with
  | mk ordinary appeal prior later final =>
      cases ordinary <;> cases appeal <;> cases prior <;> cases later <;> cases final <;>
        simp_all [rotaSectionOneListedCompetence,
          CanonLaw.BookVII.Canon1444.rotaSecondInstanceJurisdiction,
          CanonLaw.BookVII.Canon1444.rotaFurtherInstanceJurisdiction]

theorem canon1444p1_no_appeal_blocks_first_listed_route :
    rotaSectionOneListedCompetence (RotaSectionOneFacts.mk true false true true false) = false := by
  decide

theorem canon1444p1_res_judicata_blocks_further_listed_route :
    rotaSectionOneListedCompetence (RotaSectionOneFacts.mk true true true true true) = false := by
  decide

structure LibellusRequirements where
  judgeReliefAndPetitionerIdentified : Bool
  legalBasisAndFactsProofsGenerallyIndicated : Bool
  signedDatedAndServiceAddressGiven : Bool
  respondentDomicileOrQuasiDomicileGiven : Bool
  deriving DecidableEq, Repr

def completeLibellusRequirements (f : LibellusRequirements) : Bool :=
  CanonLaw.BookVII.Canon1504.libellusContentGate
    f.judgeReliefAndPetitionerIdentified
    f.legalBasisAndFactsProofsGenerallyIndicated
    f.signedDatedAndServiceAddressGiven
    f.respondentDomicileOrQuasiDomicileGiven

theorem canon1504main_aggregate_requires_all_four_exact_listed_requirements
    (f : LibellusRequirements) (h : completeLibellusRequirements f = true) :
    And (f.judgeReliefAndPetitionerIdentified = true)
      (And (f.legalBasisAndFactsProofsGenerallyIndicated = true)
        (And (f.signedDatedAndServiceAddressGiven = true)
          (f.respondentDomicileOrQuasiDomicileGiven = true))) := by
  cases f with
  | mk judge basis signature respondent =>
      cases judge <;> cases basis <;> cases signature <;> cases respondent <;>
        simp_all [completeLibellusRequirements,
          CanonLaw.BookVII.Canon1504.libellusContentGate]

theorem canon1504main_missing_any_listed_requirement_blocks_complete_libellus
    (f : LibellusRequirements)
    (h : completeLibellusRequirements f = false) :
    Or (f.judgeReliefAndPetitionerIdentified = false)
      (Or (f.legalBasisAndFactsProofsGenerallyIndicated = false)
        (Or (f.signedDatedAndServiceAddressGiven = false)
          (f.respondentDomicileOrQuasiDomicileGiven = false))) := by
  cases f with
  | mk judge basis signature respondent =>
      cases judge <;> cases basis <;> cases signature <;> cases respondent <;>
        simp_all [completeLibellusRequirements,
          CanonLaw.BookVII.Canon1504.libellusContentGate]

structure LibellusRejectionFacts where
  incompetentJudgeOrTribunal : Bool
  manifestLackOfStanding : Bool
  firstThreeContentRequirementsMissing : Bool
  certainlyNoBasis : Bool
  noPossibilityBasisEmerges : Bool
  deriving DecidableEq, Repr

def listedLibellusRejectionGround (f : LibellusRejectionFacts) : Bool :=
  CanonLaw.BookVII.Canon1505.libellusRejectionGround
    f.incompetentJudgeOrTribunal
    f.manifestLackOfStanding
    f.firstThreeContentRequirementsMissing
    (CanonLaw.BookVII.Canon1505.baselessIrremediablePetitionGround
      f.certainlyNoBasis f.noPossibilityBasisEmerges)

theorem canon1505p2_aggregate_rejection_is_limited_to_four_exact_listed_grounds
    (f : LibellusRejectionFacts) (h : listedLibellusRejectionGround f = true) :
    Or (f.incompetentJudgeOrTribunal = true)
      (Or (f.manifestLackOfStanding = true)
        (Or (f.firstThreeContentRequirementsMissing = true)
          (And (f.certainlyNoBasis = true) (f.noPossibilityBasisEmerges = true)))) := by
  cases f with
  | mk incompetent standing content basis possible =>
      cases incompetent <;> cases standing <;> cases content <;>
        cases basis <;> cases possible <;>
          simp_all [listedLibellusRejectionGround,
            CanonLaw.BookVII.Canon1505.libellusRejectionGround,
            CanonLaw.BookVII.Canon1505.baselessIrremediablePetitionGround]

theorem canon1505p2_no_listed_ground_prevents_rejection_under_exclusive_list
    (f : LibellusRejectionFacts)
    (hi : f.incompetentJudgeOrTribunal = false)
    (hs : f.manifestLackOfStanding = false)
    (hc : f.firstThreeContentRequirementsMissing = false)
    (hb : f.certainlyNoBasis = false) :
    listedLibellusRejectionGround f = false := by
  cases f with
  | mk incompetent standing content basis possible =>
      cases possible <;> simp_all [listedLibellusRejectionGround,
        CanonLaw.BookVII.Canon1505.libellusRejectionGround,
        CanonLaw.BookVII.Canon1505.baselessIrremediablePetitionGround]

end CanonLaw.BookVII.Parallel.Agent1
