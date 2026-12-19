import CanonLaw.BookVII.Parallel.Agent3

/-! Transfer tranche for 20 source-backed Book VII archive witnesses assigned
from agent 4.  Inputs below are stipulated case facts; the results describe
procedural consequences and do not certify source transcription or adjudicate
the underlying matrimonial/ordination merits. -/
namespace CanonLaw.BookVII.Parallel.Agent3Transfer

-- Source witnesses CIC:1693:p1@archive-7eb4bdf06c28 and
-- CIC:1693:p2@archive-7eb4bdf06c28. §1: ordinary contentious procedure is selected by a party or the
-- promoter; otherwise the oral contentious route applies.
def canon1693p1UseOral (partyOrPromoterRequestsOrdinary : Bool) : Bool :=
  !partyOrPromoterRequestsOrdinary

theorem canon1693p1_no_ordinary_request_requires_oral_process :
    canon1693p1UseOral false = true := by rfl

theorem canon1693p1_request_selects_ordinary_route :
    canon1693p1UseOral true = false := by rfl

-- c. 1693 §2: the second grade route is triggered only by ordinary process
-- together with an appeal; the referenced canon supplies its detailed rules.
def canon1693p2SecondGradeMustFollow1682
    (ordinaryProcessUsed appealProposed : Bool) : Bool :=
  ordinaryProcessUsed && appealProposed

theorem canon1693p2_both_predicates_trigger_1682_route :
    canon1693p2SecondGradeMustFollow1682 true true = true := by rfl

theorem canon1693p2_each_missing_predicate_prevents_trigger :
    canon1693p2SecondGradeMustFollow1682 false true = false ∧
      canon1693p2SecondGradeMustFollow1682 true false = false := by decide

-- Source witness CIC:1694:main@archive-7eb4bdf06c28. Competence is inherited from the c. 1673 matrimonial forum test.
inductive Canon1694Forum where
  | competentUnder1673
  | notCompetentUnder1673
  deriving DecidableEq, Repr

def canon1694MayHear (forum : Canon1694Forum) : Bool :=
  match forum with
  | .competentUnder1673 => true
  | .notCompetentUnder1673 => false

theorem canon1694_no_forum_outside_1673 :
    canon1694MayHear .notCompetentUnder1673 = false := by rfl

-- Source witness CIC:1695:main@archive-7eb4bdf06c28. Before acceptance, and later whenever a favorable outcome is seen,
-- pastoral efforts are due.
def canon1695PastoralMeansRequired (caseAccepted hopeOfGoodOutcome : Bool) : Bool :=
  !caseAccepted || hopeOfGoodOutcome

theorem canon1695_required_before_acceptance (hope : Bool) :
    canon1695PastoralMeansRequired false hope = true := by cases hope <;> rfl

theorem canon1695_required_when_hope_persists_after_acceptance :
    canon1695PastoralMeansRequired true true = true := by rfl

theorem canon1695_not_required_after_acceptance_without_hope :
    canon1695PastoralMeansRequired true false = false := by rfl

-- Source witness CIC:1696:main@archive-7eb4bdf06c28. These separation cases require the promoter's participation.
def canon1696Compliant (promoterActuallyParticipates : Bool) : Bool :=
  promoterActuallyParticipates

theorem canon1696_absent_promoter_makes_proceeding_noncompliant :
    canon1696Compliant false = false := by rfl

theorem canon1696_participating_promoter_satisfies_this_requirement :
    canon1696Compliant true = true := by rfl

-- Source witness CIC:1697:main@archive-7eb4bdf06c28. Either spouse may petition for dispensation; consent of the other
-- spouse is not a precondition in this canon's rule.
def canon1697MayPetition (isSpouse : Bool) (_otherSpouseConsents : Bool) : Bool :=
  isSpouse

theorem canon1697_either_spouse_may_petition_without_consent
    (consent : Bool) : canon1697MayPetition true consent = true := by cases consent <;> rfl

theorem canon1697_nonspouse_cannot_petition (consent : Bool) :
    canon1697MayPetition false consent = false := by cases consent <;> rfl

-- Source witnesses CIC:1698:p1@archive-7eb4bdf06c28 and
-- CIC:1698:p2@archive-7eb4bdf06c28. §1: fact of non-consummation and just cause are reserved to the
-- Apostolic See's cognizance.
inductive Canon1698CognizantAuthority where
  | apostolicSee
  | otherAuthority
  deriving DecidableEq, Repr

def canon1698p1MayCognize (authority : Canon1698CognizantAuthority) : Bool :=
  match authority with
  | .apostolicSee => true
  | .otherAuthority => false

theorem canon1698p1_other_authority_lacks_cognizance :
    canon1698p1MayCognize .otherAuthority = false := by rfl

-- c. 1698 §2: the dispensation itself is granted by the Roman Pontiff.
def canon1698p2MayGrant (isRomanPontiff : Bool) : Bool := isRomanPontiff

theorem canon1698p2_only_roman_pontiff_may_grant :
    canon1698p2MayGrant false = false ∧ canon1698p2MayGrant true = true := by decide

-- Source witnesses CIC:1707:p1@archive-7eb4bdf06c28 and
-- CIC:1707:p3@archive-7eb4bdf06c28. §1: without authenticated death evidence, the surviving spouse is
-- not free of the bond absent a diocesan bishop's presumption of death.
def canon1707p1BondReleased
    (authenticatedDeathDocument diocesanPresumedDeath : Bool) : Bool :=
  authenticatedDeathDocument || diocesanPresumedDeath

theorem canon1707p1_no_document_needs_bishop_declaration :
    canon1707p1BondReleased false false = false ∧
      canon1707p1BondReleased false true = true := by decide

theorem canon1707p1_authenticated_document_suffices :
    canon1707p1BondReleased true false = true := by rfl

-- c. 1707 §3: uncertainty and complexity jointly call for consultation.
def canon1707p3ConsultApostolicSee (uncertain complex : Bool) : Bool :=
  uncertain && complex

theorem canon1707p3_uncertain_complex_case_requires_consultation :
    canon1707p3ConsultApostolicSee true true = true := by rfl

theorem canon1707p3_missing_condition_not_triggered :
    canon1707p3ConsultApostolicSee false true = false ∧
      canon1707p3ConsultApostolicSee true false = false := by decide

-- Source witness CIC:1708:main@archive-7eb4bdf06c28. Accusation is available to the cleric or an Ordinary with one of
-- the specified relationships to him.
structure Canon1708AccuserFacts where
  isClericHimself : Bool
  isOrdinary : Bool
  clericIsSubjectToOrdinary : Bool
  ordainedInOrdinaryDiocese : Bool
  deriving DecidableEq, Repr

def canon1708MayAccuse (f : Canon1708AccuserFacts) : Bool :=
  f.isClericHimself ||
    (f.isOrdinary && (f.clericIsSubjectToOrdinary || f.ordainedInOrdinaryDiocese))

theorem canon1708_cleric_can_accuse (f : Canon1708AccuserFacts)
    (h : f.isClericHimself = true) : canon1708MayAccuse f = true := by
  simp [canon1708MayAccuse, h]

theorem canon1708_ordinary_needs_subject_or_ordination_link :
    canon1708MayAccuse ⟨false, true, false, false⟩ = false ∧
      canon1708MayAccuse ⟨false, true, true, false⟩ = true ∧
      canon1708MayAccuse ⟨false, true, false, true⟩ = true := by decide

-- Source witnesses CIC:1709:p1@archive-7eb4bdf06c28 and
-- CIC:1709:p2@archive-7eb4bdf06c28. §1: the competent Congregation determines the adjudicating forum.
inductive Canon1709Forum where
  | congregation
  | designatedTribunal
  deriving DecidableEq, Repr

def canon1709CompetentCongregationDecides (libellusSentToCompetentCongregation : Bool) : Bool :=
  libellusSentToCompetentCongregation

def canon1709ForumSelected
    (libellusSentToCompetentCongregation congregationKeepsCase : Bool) :
    Option Canon1709Forum :=
  if !libellusSentToCompetentCongregation then none
  else if congregationKeepsCase then some .congregation
  else some .designatedTribunal

theorem canon1709_wrong_recipient_does_not_satisfy_referral :
    canon1709CompetentCongregationDecides false = false := by rfl

theorem canon1709_competent_congregation_selects_one_of_two_forums :
    canon1709ForumSelected true true = some .congregation ∧
      canon1709ForumSelected true false = some .designatedTribunal := by decide

theorem canon1709_no_referral_yields_no_forum_selection :
    canon1709ForumSelected false true = none ∧
      canon1709ForumSelected false false = none := by decide

-- c. 1709 §2: sending the libellus itself prohibits exercise of orders.
def canon1709p2MayExerciseOrders (libellusSent : Bool) : Bool := !libellusSent

theorem canon1709p2_filing_prohibits_exercise :
    canon1709p2MayExerciseOrders true = false := by rfl

theorem canon1709p2_before_filing_no_this_canon_prohibition :
    canon1709p2MayExerciseOrders false = true := by rfl

-- Source witness CIC:1710:main@archive-7eb4bdf06c28. Remitted cases use general/ordinary contentious rules unless the
-- nature of the matter obstructs them, always preserving this title's rules.
def canon1710UseSupplementaryOrdinaryRules
    (remittedToTribunal natureObstructs : Bool) : Bool :=
  remittedToTribunal && !natureObstructs

theorem canon1710_remittance_without_obstacle_uses_supplementary_rules :
    canon1710UseSupplementaryOrdinaryRules true false = true := by rfl

theorem canon1710_no_remittance_or_obstacle_blocks_supplementation :
    canon1710UseSupplementaryOrdinaryRules false false = false ∧
      canon1710UseSupplementaryOrdinaryRules true true = false := by decide

-- Source witness CIC:1711:main@archive-7eb4bdf06c28. The defender of the bond in these cases inherits the matrimonial
-- defender's rights and duties (modeled as equality of the two profiles).
structure Canon1711DefenderProfile where
  rights : Nat
  duties : Nat
  deriving DecidableEq, Repr

def canon1711ProfileComplies
    (ordinationCase matrimonialProfile : Canon1711DefenderProfile) : Bool :=
  decide (ordinationCase = matrimonialProfile)

theorem canon1711_equal_profile_complies (p : Canon1711DefenderProfile) :
    canon1711ProfileComplies p p = true := by simp [canon1711ProfileComplies]

theorem canon1711_missing_a_duty_is_noncompliant :
    canon1711ProfileComplies ⟨2, 1⟩ ⟨2, 2⟩ = false := by decide

-- Source witness CIC:1712:main@archive-7eb4bdf06c28. The specified second confirming sentence triggers the listed status
-- effects; the theorem does not model a substantive merits decision.
structure Canon1712StatusEffects where
  losesClericalRights : Bool
  freedFromObligations : Bool
  deriving DecidableEq, Repr

def canon1712Effects (secondSentenceConfirmsNullity : Bool) : Canon1712StatusEffects :=
  if secondSentenceConfirmsNullity then ⟨true, true⟩ else ⟨false, false⟩

theorem canon1712_second_confirmation_triggers_both_effects :
    canon1712Effects true = ⟨true, true⟩ := by rfl

theorem canon1712_first_or_nonconfirming_sentence_not_enough :
    canon1712Effects false = ⟨false, false⟩ := by rfl

-- Source witness CIC:1713:main@archive-7eb4bdf06c28. The parties may use settlement/reconciliation or submit the dispute
-- to one or more arbitrators. These are distinct resolution routes.
inductive Canon1713ResolutionRoute where
  | settlementOrReconciliation
  | arbitration (arbitrators : Nat)
  deriving DecidableEq, Repr

def canon1713RouteAvailable (route : Canon1713ResolutionRoute) : Bool :=
  match route with
  | .settlementOrReconciliation => true
  | .arbitration 0 => false
  | .arbitration _ => true

theorem canon1713_settlement_route_available :
    canon1713RouteAvailable .settlementOrReconciliation = true := by rfl

theorem canon1713_arbitration_requires_at_least_one_arbitrator :
    canon1713RouteAvailable (.arbitration 0) = false ∧
      canon1713RouteAvailable (.arbitration 1) = true := by decide

-- Source witness CIC:1714:main@archive-7eb4bdf06c28. Select party-chosen norms, else conference norms if promulgated,
-- else civil law in the place where the agreement was made.
inductive Canon1714ApplicableNorm where
  | selectedByParties
  | bishopsConference
  | localCivilLaw
  deriving DecidableEq, Repr

def canon1714ApplicableNorm
    (partiesSelected conferenceLawExists : Bool) : Canon1714ApplicableNorm :=
  if partiesSelected then .selectedByParties
  else if conferenceLawExists then .bishopsConference
  else .localCivilLaw

theorem canon1714_party_choice_has_priority :
    canon1714ApplicableNorm true true = .selectedByParties := by rfl

theorem canon1714_conference_law_is_fallback :
    canon1714ApplicableNorm false true = .bishopsConference := by rfl

theorem canon1714_local_civil_law_is_last_fallback :
    canon1714ApplicableNorm false false = .localCivilLaw := by rfl

-- Source witnesses CIC:1715:p1@archive-7eb4bdf06c28 and
-- CIC:1715:p2@archive-7eb4bdf06c28. §1: public-good and otherwise non-disposable matters cannot be
-- validly transacted or compromised.
def canon1715p1TransactionValid (publicGood nonDisposable : Bool) : Bool :=
  !publicGood && !nonDisposable

theorem canon1715p1_restricted_subjects_bar_valid_transaction :
    canon1715p1TransactionValid true false = false ∧
      canon1715p1TransactionValid false true = false := by decide

theorem canon1715p1_disposable_private_matter_can_pass_this_gate :
    canon1715p1TransactionValid false false = true := by rfl

-- c. 1715 §2: where ecclesiastical temporal goods are involved and the matter
-- calls for it, alienation formalities are a condition of compliance.
def canon1715p2FormalitiesRequired (ecclesiasticalTemporalGoods matterRequires : Bool) : Bool :=
  ecclesiasticalTemporalGoods && matterRequires

theorem canon1715p2_required_only_when_goods_and_matter_trigger :
    canon1715p2FormalitiesRequired true true = true ∧
      canon1715p2FormalitiesRequired false true = false ∧
      canon1715p2FormalitiesRequired true false = false := by decide

end CanonLaw.BookVII.Parallel.Agent3Transfer
