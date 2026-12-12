import CanonLaw.BookII.Canon230
import CanonLaw.BookII.Canon296
import CanonLaw.BookII.Canon418
import CanonLaw.BookII.Canon455
import CanonLaw.BookII.Canon463
import CanonLaw.BookII.Canon487
import CanonLaw.BookII.Canon656
import CanonLaw.BookIII.Canon766
import CanonLaw.BookIII.Canon767
import CanonLaw.BookIII.Canon803
import CanonLaw.BookIII.Canon808
import CanonLaw.BookIII.Canon817
import CanonLaw.BookIII.Canon825
import CanonLaw.BookIII.Canon830
import CanonLaw.BookIII.Canon833

namespace CanonLaw.Review.BooksIIIII
open CanonLaw.BookII CanonLaw.BookIII

/-- A local set of prerequisites for a conference decree: the voting gate and
    the independently supplied conditions of binding force. -/
def conferenceDecreeRoute (universal mandate : Bool) (yes eligible : Nat)
    (review promulgation effective : Bool) : Bool :=
  Canon455.bindingDecreeGate (Canon455.decreeVotingGate universal mandate yes eligible)
    review promulgation effective

theorem unanimous_vote_cannot_supply_missing_competence (votes : Nat)
    (review promulgation effective : Bool) :
    conferenceDecreeRoute false false votes votes review promulgation effective = false := by
  simp [conferenceDecreeRoute, Canon455.decreeVotingGate, Canon455.bindingDecreeGate]

theorem no_binding_force_without_review (universal mandate : Bool) (yes eligible : Nat)
    (promulgation effective : Bool) :
    conferenceDecreeRoute universal mandate yes eligible false promulgation effective = false := by
  simp [conferenceDecreeRoute, Canon455.bindingDecreeGate]

theorem transfer_notice_does_not_make_old_see_vacant :
    Canon418.oldSeeVacantByTransfer true false = false ∧
    Canon418.transferredBishopAdministratorPowers true false = true ∧
    Canon418.transferredBishopFullRemuneration true false = true := by decide

theorem former_vicar_exception_preserved :
    Canon418.formerVicarPowerCeases true false true = false := by decide

theorem no_substitute_fails_deanery_selection (priests : Nat) (electorate : Bool) :
    Canon463.synodDeaneryPriestSelectionGate priests false electorate = false := by
  simp [Canon463.synodDeaneryPriestSelectionGate]

theorem council_selection_not_replaced_at_will (bishopAlternative : Bool) :
    Canon463.synodLaySelectionRoute true true false bishopAlternative = false := by
  cases bishopAlternative <;> decide

theorem cooperation_agreement_does_not_displace_canon107 :
    Canon296.cooperationAgreementRoute true true = true ∧
    Canon296.cooperationAgreementGate2023 true true false = false := by decide

theorem instituted_ministry_does_not_supply_pay_title :
    Canon230.stableMinistryEligibility true true true = true ∧
    Canon230.institutionAloneNoPayTitle true true = true := by decide

theorem valid_novitiate_not_sufficient_for_profession (a b c d : Bool) :
    Canon656.temporaryProfessionValidityGate 17 true a b c d = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem lay_permission_not_homily_permission (need norms permission : Bool) :
    Canon766.layPreachingGate true true need norms permission true = false := by
  cases need <;> cases norms <;> cases permission <;> decide

theorem weekday_recommendation_distinct_from_sunday_duty :
    Canon767.weekdayHomilyRecommended true true = true ∧
    Canon767.homilyDuty true false false = false := by decide

theorem grave_cause_removes_sunday_homily_duty :
    Canon767.homilyDuty true true true = false := by decide

theorem recognition_does_not_grant_name :
    Canon803.catholicSchoolRecognition true false false = true ∧
    Canon803.catholicNameGate false = false := by decide

theorem catholic_name_consent_not_canonical_degree_authority :
    Canon808.catholicUniversityNameGate true = true ∧
    Canon817.canonicalDegreeGate false false = false := by decide

theorem scripture_original_approval_distinct_from_translation :
    Canon825.scripturePublicationApprovalGate true false = true ∧
    Canon825.scriptureTranslationGate true false = false := by decide

theorem favorable_censor_opinion_not_permission (name time place : Bool) :
    Canon830.ordinaryPublicationPermissionRoute true false name time place = false := by
  cases name <;> cases time <;> cases place <;> decide

theorem ordinary_not_replacement_for_present_chancellor :
    Canon833.rectorProfessionWitnessRoute false false true = false := by decide

theorem university_teacher_profession_not_limited_to_catholic_universities :
    Canon833.universityTeacherProfessionDuty true true true = true := by decide

end CanonLaw.Review.BooksIIIII
