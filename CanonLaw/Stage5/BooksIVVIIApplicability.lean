import CanonLaw.Stage5.LegislativeApplicability
import CanonLaw.Versions.Generated
import CanonLaw.Stage4.ConsecratedLife
import CanonLaw.Stage4.Matrimony
import CanonLaw.BookVII.ProceduralRules

/-! Focused Book IV/VII links. The generated dates and keys are recorded
legislative evidence; the local substantive judgments remain separate inputs.
No theorem below certifies a law-in-force snapshot or a judicial decision. -/
namespace CanonLaw.Stage5.BooksIVVIIApplicability

open CanonLaw.Stage5.LegislativeApplicability
open CanonLaw.Stage4

def canon604VersionKey : String := "CIC:604:p3:competentias_2022"
def canon1675VersionKey : String := "CIC:1675:whole:mitis_iudex_2015"

theorem canon604_day_before_recorded_effect_is_unresolved :
    recordedVersion CanonLaw.VersionData.history "CIC:604:p3:all"
      738200 canon604VersionKey = .unresolved := by decide

theorem canon604_recorded_effect_day_selects_amendment :
    recordedVersion CanonLaw.VersionData.history "CIC:604:p3:all"
      738201 canon604VersionKey = .confirmed := by decide

theorem canon1675_day_before_recorded_effect_is_unresolved :
    recordedVersion CanonLaw.VersionData.history "CIC:1675:whole:all"
      735939 canon1675VersionKey = .unresolved := by decide

theorem canon1675_recorded_effect_day_selects_replacement :
    recordedVersion CanonLaw.VersionData.history "CIC:1675:whole:all"
      735940 canon1675VersionKey = .confirmed := by decide

/-- C.604 §3: a source-specific authority finding, selected version, and
case-level territory are all required. A confirmed generic gate alone does
not supply the association's level or the issuer's territorial competence. -/
def Canon604ReviewedRoute (c : Case)
    (a : ConsecratedLife.ConsecratedVirginAssociationCompetence) : Prop :=
  c.provision = "CIC:604:p3:all" ∧
  c.versionKey = canon604VersionKey ∧ assess c = .confirmed ∧
  ConsecratedLife.ConsecratedVirginAssociationAuthorityByCanon604p3 a

theorem canon604_diocesan_route_requires_its_own_territory (c : Case)
    (a : ConsecratedLife.ConsecratedVirginAssociationCompetence)
    (route : Canon604ReviewedRoute c a)
    (diocesan : a.diocesanAssociation) :
    a.diocesanBishopRecognizesAndErects ∧ a.withinDiocesanTerritory :=
  route.2.2.2.1 diocesan

theorem canon604_national_route_requires_conference_territory (c : Case)
    (a : ConsecratedLife.ConsecratedVirginAssociationCompetence)
    (route : Canon604ReviewedRoute c a)
    (national : a.nationalAssociation) :
    a.bishopsConferenceRecognizesAndErects ∧ a.withinConferenceTerritory :=
  route.2.2.2.2 national

/-- C.1071 is a license or necessity condition for the identified restricted
marriage route. This is not a finding of marriage invalidity. -/
def Canon1071ReviewedRoute (c : Case) (m : Matrimony.MarriagePreparation) : Prop :=
  c.provision = "CIC:1071:p1:all" ∧ assess c = .confirmed ∧
  Matrimony.MarriageAssistanceLicenseByCanon1071 m

theorem canon1071_restricted_case_needs_license_or_necessity (c : Case)
    (m : Matrimony.MarriagePreparation)
    (route : Canon1071ReviewedRoute c m)
    (restricted : m.partiesAreVagrants ∨ m.civilLawBarsOrDoesNotRecognizeMarriage ∨
      m.naturalObligationsToPriorPartnerOrChildren ∨
      m.partyNotoriouslyAbandonedCatholicFaith ∨ m.partyBoundByCensure ∨
      (m.minorChildOfFamily ∧ m.parentsUnawareOrReasonablyOpposed) ∨
      m.marriageByProxy) :
    m.ordinaryLicenseForAssistance ∨ m.necessityForAssistance :=
  Matrimony.canon1071_restricted_marriage_cases_require_ordinary_license_or_necessity
    m route.2.2 restricted

/-- C.1630's usable-day count is external to the temporal version selector.
A timely appeal requires both an assessed applicable provision and the
source-specific deadline condition. -/
def Canon1630ReviewedRoute (c : Case) (usableDaysElapsed : Nat) : Prop :=
  c.provision = "CIC:1630:p1:all" ∧ assess c = .confirmed ∧
    CanonLaw.BookVII.ProceduralRules.judicialAppealInTime usableDaysElapsed = true

theorem canon1630_sixteenth_usable_day_has_no_route (c : Case) :
    ¬ Canon1630ReviewedRoute c 16 := by
  intro route
  have late := CanonLaw.BookVII.ProceduralRules.canon1630_sixteenth_usable_day_is_late
  exact Bool.false_ne_true (late ▸ route.2.2)

end CanonLaw.Stage5.BooksIVVIIApplicability
