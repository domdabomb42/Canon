import CanonLaw.Stage4.Adoption
import CanonLaw.Stage4.BaptismalAscription
import CanonLaw.Stage4.ChurchAscriptionTransfer
import CanonLaw.Stage4.CollegialVoting
import CanonLaw.Stage4.DomicileDerivation
import CanonLaw.Stage4.JuridicAggregates
import CanonLaw.Stage4.JuridicPersonPublicity
import CanonLaw.Stage4.JuridicPersonPurpose
import CanonLaw.Stage4.JuridicStatuteApproval
import CanonLaw.Stage4.JuridicSubjectStatus
import CanonLaw.Stage4.KinshipEffects
import CanonLaw.Stage4.OriginAndSpousalHomeReadings
import CanonLaw.Stage4.ResidenceReckoning
import CanonLaw.Stage4.SubjectAndRepresentation


-- CIC:102:p3@reconciled
open CanonLaw.Stage4 in
theorem worker1_c102p3_existing_without_acquisition (w : ResidenceReckoning.ResidenceWorld) (f : PersonsAndDomicile.PlaceFacts) (map : PersonsAndDomicile.EcclesiasticalMap) (p : CanonLaw.Ontology.PhysicalPersonId) (parish : CanonLaw.Ontology.TerritoryId) (t : CanonLaw.Ontology.Instant) (recognized : w.scopeRecognizedAt (.parish parish) t) (held : PersonsAndDomicile.parochialHome f p parish t) (_noNewHome : Not (ResidenceReckoning.DomicileAcquired w p (.parish parish) t)) : ResidenceReckoning.classifiedExistingHome w f map p (.parish parish) t := ResidenceReckoning.existing_parish_home_classified_without_new_acquisition w f map p parish t recognized held
#print axioms worker1_c102p3_existing_without_acquisition
open CanonLaw.Stage4 in
theorem worker1_c102p3_only_diocese_home (w : ResidenceReckoning.ResidenceWorld) (f : PersonsAndDomicile.PlaceFacts) (map : PersonsAndDomicile.EcclesiasticalMap) (p : CanonLaw.Ontology.PhysicalPersonId) (diocese : CanonLaw.Ontology.TerritoryId) (t : CanonLaw.Ontology.Instant) (recognized : w.scopeRecognizedAt (.diocese diocese) t) (home : PersonsAndDomicile.diocesanOnlyHome map f p diocese t) : ResidenceReckoning.classifiedExistingHome w f map p (.diocese diocese) t := ResidenceReckoning.diocesan_only_home_classified_without_parish w f map p diocese t recognized home
#print axioms worker1_c102p3_only_diocese_home

-- CIC:103:main@reconciled
open CanonLaw.Stage4.DomicileDerivation in
theorem worker1_c103_no_attached_house_at_place (m : ReligiousHouseModel) (p : CanonLaw.Ontology.PhysicalPersonId) (place : CanonLaw.Ontology.TerritoryId) (t : CanonLaw.Ontology.Instant) (notAttached : forall house, m.houseLocatedAt house place t -> Not (m.attachedTo p house t)) : Not (Canon103Domicile m p place t) := by
  intro domicile
  cases domicile with
  | attached _ house _ _ attached _ located => exact notAttached house located attached
#print axioms worker1_c103_no_attached_house_at_place

-- CIC:104:main@reconciled
open CanonLaw.Stage4.DomicileDerivation in
theorem worker1_c104_marriage_relevant_instant (c : SpousesHomeCase) : c.recognizedMarriageAt c.spouseOne c.spouseTwo c.instant := c.married
#print axioms worker1_c104_marriage_relevant_instant
open CanonLaw.Stage4.DomicileDerivation in
theorem worker1_c104_permission_for_both_without_home (c : SpousesHomeCase) (separated : c.legitimateSeparation) (_noCommon : Not (ActuallyCommonHome c)) : And (MayKeepOwnHomeByCanon104 c c.spouseOne) (MayKeepOwnHomeByCanon104 c c.spouseTwo) := both_spouses_may_keep_own_home_after_separation c separated
#print axioms worker1_c104_permission_for_both_without_home

-- CIC:105:p1@reconciled
open CanonLaw.Stage4.DomicileDerivation in
theorem worker1_c105p1_own_home_unrecognized_territory (m : CustodialHomeModel) (p : CanonLaw.Ontology.PhysicalPersonId) (place : CanonLaw.Ontology.TerritoryId) (notScope : Not (m.recognizedEcclesiasticalTerritory place m.age.instant)) : And (Not (Canon105OwnQuasiDomicileGround m p place)) (Not (Canon105OwnDomicileGround m p place)) := And.intro (fun ground => notScope ground.2.2.1) (fun ground => notScope ground.2.2.1)
#print axioms worker1_c105p1_own_home_unrecognized_territory

-- CIC:105:p2@reconciled
open CanonLaw.Stage4.DomicileDerivation in
theorem worker1_c105p2_distinct_places_inherited (m : CustodialHomeModel) (p guardian : CanonLaw.Ontology.PhysicalPersonId) (a b : CanonLaw.Ontology.TerritoryId) (_differentPlaces : Ne a b) (different : Ne guardian p) (care : m.legitimateCareOtherThanMinority p guardian m.age.instant) (domicile : m.homes.domicile guardian a m.age.instant) (quasi : m.homes.quasiDomicile guardian b m.age.instant) : And (InheritedHomeByCanon105 m p .domicile a) (InheritedHomeByCanon105 m p .quasiDomicile b) := legitimate_other_care_inherits_both_home_kinds m p guardian a b different care domicile quasi
#print axioms worker1_c105p2_distinct_places_inherited

-- CIC:106:main@reconciled
open CanonLaw.Stage4.DomicileDerivation in
theorem worker1_c106_loss_with_reacquisition (c : DepartureModel) (kind : HomeKind) (ground : Canon106LossGround c kind) (_reacquired : c.reacquiredBetween kind c.person c.place c.departure.occurredAt c.later) : HomeLostByCanon106 c kind := canon106_ground_produces_legal_loss c kind ground
#print axioms worker1_c106_loss_with_reacquisition
open CanonLaw.Stage4.DomicileDerivation in
theorem worker1_c106_no_reacquisition_later_absence (c : DepartureModel) (kind : HomeKind) (lost : HomeLostByCanon106 c kind) (none : Not (c.reacquiredBetween kind c.person c.place c.departure.occurredAt c.later)) : Not (kind.held c.after c.person c.place c.later) := canon106_legal_loss_matches_later_state c kind lost none
#print axioms worker1_c106_no_reacquisition_later_absence

-- CIC:107:p1@reconciled
open CanonLaw.Stage4.DomicileDerivation in
theorem worker1_c107p1_unrecognized_pastor_office (m : PastoralTerritoryModel) (p : CanonLaw.Ontology.PhysicalPersonId) (t : CanonLaw.Ontology.Instant) (office : CanonLaw.Ontology.OfficeId) (absent : forall parish, Not (m.canonicallyPastorOfficeForParish office parish t)) : Not (ProperPastorByCanon107 m p t office) := by
  intro proper
  cases proper with
  | parochialHome parish _ recognized => exact absent parish recognized
  | transientResidence parish _ _ recognized => exact absent parish recognized
  | diocesanOnlyResidence diocese parish _ _ _ _ recognized => exact absent parish recognized
#print axioms worker1_c107p1_unrecognized_pastor_office

-- CIC:107:p2@reconciled
open CanonLaw.Stage4.DomicileDerivation in
theorem worker1_c107p2_diocesan_residence_without_parish (m : PastoralTerritoryModel) (p : CanonLaw.Ontology.PhysicalPersonId) (d : CanonLaw.Ontology.TerritoryId) (t : CanonLaw.Ontology.Instant) (transient : CanonLaw.Stage4.PersonsAndDomicile.transientAt m.facts p t) (residence : m.currentlyResidesInDiocese p d t) (ordinary : m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf d) d t) (_noParish : forall parish, Not (m.currentlyResidesInParish p parish t)) : ProperOrdinaryByCanon107 m p t (m.ordinaryOf d) := transient_diocesan_residence_yields_local_ordinary m p d t transient residence ordinary
#print axioms worker1_c107p2_diocesan_residence_without_parish

-- CIC:107:p3@reconciled
open CanonLaw.Stage4 in
theorem worker1_c107p3_actual_parish_home_excludes_only_diocesan (m : DomicileDerivation.PastoralTerritoryModel) (p : CanonLaw.Ontology.PhysicalPersonId) (parish : CanonLaw.Ontology.TerritoryId) (t : CanonLaw.Ontology.Instant) (recognized : m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish t) (home : PersonsAndDomicile.parochialHome m.facts p parish t) : Not (DomicileDerivation.NoParochialHomeAnywhere m p t) := fun none => none parish recognized home
#print axioms worker1_c107p3_actual_parish_home_excludes_only_diocesan
open CanonLaw.Stage4 in
theorem worker1_c107p3_actual_residence_outside_domicile_diocese (m : DomicileDerivation.PastoralTerritoryModel) (p : CanonLaw.Ontology.PhysicalPersonId) (parish diocese : CanonLaw.Ontology.TerritoryId) (t : CanonLaw.Ontology.Instant) (onlyDiocesan : PersonsAndDomicile.diocesanOnlyHome m.map m.facts p diocese t) (ordinary : m.canonicallyOrdinaryOfficeForDiocese (m.ordinaryOf diocese) diocese t) (noParishHome : DomicileDerivation.NoParochialHomeAnywhere m p t) (present : m.currentlyResidesInParish p parish t) (pastor : m.canonicallyPastorOfficeForParish (m.pastorOf parish) parish t) (_outside : Not (m.map.parishOf parish diocese)) : DomicileDerivation.ProperPastorByCanon107 m p t (m.pastorOf parish) := (DomicileDerivation.diocesan_only_home_uses_actual_parish_for_pastor m p parish diocese t onlyDiocesan ordinary noParishHome present pastor).1
#print axioms worker1_c107p3_actual_residence_outside_domicile_diocese

-- CIC:108:p1@reconciled
open CanonLaw.Stage4.KinshipEffects in
theorem worker1_c108p1_no_zero_and_symmetric (g : Genealogy) p q k : And (Not (BloodRelatedAtDegree g p q k 0)) (forall d, BloodRelatedAtDegree g p q k d -> BloodRelatedAtDegree g q p k d) := by
  constructor
  · intro h
    have positive := validated_blood_relation_has_positive_degree g p q k 0 h
    omega
  · intro d h
    exact validated_blood_relation_is_symmetric g p q k d h
#print axioms worker1_c108p1_no_zero_and_symmetric

-- CIC:108:p2@reconciled
open CanonLaw.Stage4.KinshipEffects CanonLaw.Ontology in
theorem worker1_c108p2_immediate_child_one (v : ValidatedLine) child (shape : v.line = .direct child []) : v.classification = (.direct, 1) := by
  simpa using canon108_direct_degree_counts_validated_generations v child [] shape
#print axioms worker1_c108p2_immediate_child_one

-- CIC:108:p3@reconciled
open CanonLaw.Stage4.KinshipEffects CanonLaw.Ontology in
theorem worker1_c108p3_unequal_branches_sum (v : ValidatedLine) l r s (shape : v.line = .collateral l [] r [s]) : v.classification = (.collateral, 3) := by
  simpa using canon108_collateral_degree_counts_both_validated_branches v l r [] [s] shape
#print axioms worker1_c108p3_unequal_branches_sum

-- CIC:109:p1@reconciled
open CanonLaw.Stage4.KinshipEffects in
theorem worker1_c109p1_relative_to_husband (c : AffinityCase) r k d (marriage : c.validMarriage c.husband c.wife) (blood : BloodRelatedAtDegree c.genealogy c.wife r k d) (unconsummated : Not c.consummated) : AffinityByCanon109 c r c.husband k d := by
  exact canon109_affinity_is_symmetric c c.husband r k d (unconsummated_valid_marriage_keeps_affinity_route c r k d marriage unconsummated blood)
#print axioms worker1_c109p1_relative_to_husband
open CanonLaw.Stage4.KinshipEffects in
theorem worker1_c109p1_invalid_even_if_consum (c : AffinityCase) p q k d (_consummated : c.consummated) (invalid : Not (c.validMarriage c.husband c.wife)) : Not (AffinityByCanon109 c p q k d) := no_valid_marriage_no_canon109_affinity c p q k d invalid
#print axioms worker1_c109p1_invalid_even_if_consum

-- CIC:109:p2@reconciled
open CanonLaw.Stage4.KinshipEffects in
theorem worker1_c109p2_same_collateral_degree (c : AffinityCase) r (m : c.validMarriage c.husband c.wife) (b : BloodRelatedAtDegree c.genealogy c.husband r .collateral 3) : AffinityByCanon109 c r c.wife .collateral 3 := by
  exact canon109_affinity_is_symmetric c c.wife r .collateral 3 (valid_marriage_transfers_husbands_blood_degree_to_wife c r .collateral 3 m b)
#print axioms worker1_c109p2_same_collateral_degree

-- CIC:110:main@reconciled
open CanonLaw.Stage4.Adoption in
theorem worker1_c110_every_listed_and_no_unlisted (c : AdoptionCase) (ok : c.compliesWithCivilAdoptionLaw c.adoption.id c.jurisdiction) p : (ConsideredChildOfByCanon110 c p <-> p ∈ c.adopters) := by
  constructor
  · intro h
    cases h with
    | civilAdoption _ included => exact included
  · exact compliant_adoption_establishes_child_status_for_every_adopter c ok p
#print axioms worker1_c110_every_listed_and_no_unlisted

-- CIC:111:main@CIC:111:whole:de_concordia_2016
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111_whole_sole_mother_not_father_default (c : SoleCatholicParentCase) (m : c.baptism.isCatholic c.baptism.mother) (f : Not (c.baptism.isCatholic c.baptism.father)) : And (AscribedByCanon111p2 c c.baptism.base.motherChurch) (Not (AscribedByCanon111p1 c.baptism c.baptism.base.fatherChurch)) := by
  have status := sole_catholic_mother_ascribes_child_to_mothers_church c m f
  exact ⟨status, canon111p2_sole_parent_excludes_canon111p1 c _ _ status⟩
#print axioms worker1_c111_whole_sole_mother_not_father_default
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111_whole_p3_actual_event (c : AdolescentBaptismChoiceCase) (h : AscribedByCanon111p3Latin c) : And (c.baptismOf c.base.event.id c.base.person) (c.freelyChoosesForBaptism c.choiceAct c.base.event.id c.base.person c.chosen) := canon111p3_ascription_requires_received_baptism_and_free_choice c h
#print axioms worker1_c111_whole_p3_actual_event

-- CIC:111:p1@CIC:111:whole:de_concordia_2016
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111p1_two_parent_default (c : BaptismalAscriptionCase) (f : c.isCatholic c.father) (m : c.isCatholic c.mother) (no : Not (c.parentalAgreementFor c.father c.mother c.base.person c.latinChurch)) : AscribedByCanon111p1 c c.base.fatherChurch := absent_parental_agreement_selects_fathers_church c f m no
#print axioms worker1_c111p1_two_parent_default
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111p1_non_catholic_father_blocks (c : BaptismalAscriptionCase) q (f : Not (c.isCatholic c.father)) : Not (AscribedByCanon111p1 c q) := by
  intro h
  exact f (canon111p1_requires_both_catholic_parents c q h).1
#print axioms worker1_c111p1_non_catholic_father_blocks

-- CIC:111:p1@reconciled
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111_archive_p1_both_latin (c : BaptismalAscriptionCase) (fc : c.isCatholic c.father) (mc : c.isCatholic c.mother) (f : c.base.fatherChurch = c.latinChurch) (m : c.base.motherChurch = c.latinChurch) : AscribedByCanon111p1 c c.latinChurch := both_latin_parents_ascribe_baptized_child_to_latin_church c fc mc f m
#print axioms worker1_c111_archive_p1_both_latin
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111_archive_p1_mother_not_catholic_blocks (c : BaptismalAscriptionCase) q (m : Not (c.isCatholic c.mother)) : Not (AscribedByCanon111p1 c q) := by
  intro h
  exact m (canon111p1_requires_both_catholic_parents c q h).2
#print axioms worker1_c111_archive_p1_mother_not_catholic_blocks

-- CIC:111:p2@CIC:111:whole:de_concordia_2016
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111p2_sole_father_excludes_p1 (c : SoleCatholicParentCase) (f : c.baptism.isCatholic c.baptism.father) (m : Not (c.baptism.isCatholic c.baptism.mother)) q : And (AscribedByCanon111p2 c c.baptism.base.fatherChurch) (Not (AscribedByCanon111p1 c.baptism q)) := by
  have status := sole_catholic_father_ascribes_child_to_fathers_church c f m
  exact ⟨status, canon111p2_sole_parent_excludes_canon111p1 c _ q status⟩
#print axioms worker1_c111p2_sole_father_excludes_p1
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111p2_not_both (c : SoleCatholicParentCase) q (f : c.baptism.isCatholic c.baptism.father) (m : c.baptism.isCatholic c.baptism.mother) : Not (AscribedByCanon111p2 c q) := by
  intro h
  cases h with
  | father _ nm => exact nm m
  | mother _ nf => exact nf f
#print axioms worker1_c111p2_not_both

-- CIC:111:p2@reconciled
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111_archive_p2_sole_mother (c : SoleCatholicParentCase) (m : c.baptism.isCatholic c.baptism.mother) (f : Not (c.baptism.isCatholic c.baptism.father)) (q : CanonLaw.Stage4.AscriptionPrescription.ChurchId) : And (AscribedByCanon111p2 c c.baptism.base.motherChurch) (Not (AscribedByCanon111p1 c.baptism q)) := by
  have h := sole_catholic_mother_ascribes_child_to_mothers_church c m f
  exact ⟨h, canon111p2_sole_parent_excludes_canon111p1 c _ q h⟩
#print axioms worker1_c111_archive_p2_sole_mother
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111_archive_p2_neither (c : SoleCatholicParentCase) q (f : Not (c.baptism.isCatholic c.baptism.father)) (m : Not (c.baptism.isCatholic c.baptism.mother)) : Not (AscribedByCanon111p2 c q) := neither_catholic_parent_has_no_canon111p2_route c f m q
#print axioms worker1_c111_archive_p2_neither

-- CIC:111:p3@CIC:111:whole:de_concordia_2016
open CanonLaw.Stage4.BaptismalAscription CanonLaw.Stage4.AscriptionPrescription CanonLaw.Ontology in
theorem worker1_c111p3_permission_before_exercise (candidate : Prop) (age : Age) (latin : ChurchId) (other : ChurchId -> Prop) (eligible : candidate) (fourteen : 14 <= age.completedYears) : BaptismChoicePermittedByCanon111p3 candidate age latin latin other := canon111p3_candidate_can_choose_latin_before_baptism candidate age latin other eligible fourteen
#print axioms worker1_c111p3_permission_before_exercise
open CanonLaw.Stage4.BaptismalAscription in
theorem worker1_c111p3_under_14 (c : AdolescentBaptismChoiceCase) (under : c.age.completedYears < 14) : Not (AscribedByCanon111p3Latin c) := thirteen_completed_years_do_not_meet_choice_route c under
#print axioms worker1_c111p3_under_14

-- CIC:111:p3@reconciled
open CanonLaw.Stage4.BaptismalAscription CanonLaw.Stage4.AscriptionPrescription CanonLaw.Ontology in
theorem worker1_c111_archive_p3_other_allowed (candidate : Prop) (age : Age) (chosen latin : ChurchId) (other : ChurchId -> Prop) (eligible : candidate) (fourteen : 14 <= age.completedYears) (valid : other chosen) : BaptismChoicePermittedByCanon111p3 candidate age chosen latin other := ⟨eligible, fourteen, Or.inr valid⟩
#print axioms worker1_c111_archive_p3_other_allowed
open CanonLaw.Stage4.BaptismalAscription CanonLaw.Stage4.AscriptionPrescription CanonLaw.Ontology in
theorem worker1_c111_archive_p3_nonchurch_blocked (candidate : Prop) (age : Age) (chosen latin : ChurchId) (other : ChurchId -> Prop) (nonLatin : Ne chosen latin) (nonOther : Not (other chosen)) : Not (BaptismChoicePermittedByCanon111p3 candidate age chosen latin other) := by
  intro h
  exact h.2.2.elim nonLatin nonOther
#print axioms worker1_c111_archive_p3_nonchurch_blocked

-- CIC:112:main@CIC:112:whole:de_concordia_2016
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_whole_permission_unmarried (c : ChurchTransferCase) (_unmarried : forall e s, Not (c.marriageOf e c.person s)) (permission : ApostolicPermissionRoute c) : TransferByCanon112p1 c := .apostolicPermission permission
#print axioms worker1_c112_whole_permission_unmarried
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_whole_duty_survives_omission (c : TransferDeclarationCase) t (effect : EffectByCanon112p3Latin c t) (omission : Not (c.enteredInBaptismRegister c.transfer.person c.transfer.baptism c.transfer.targetChurch t)) : And (BaptismRegisterDutyByCanon112p3Latin c) (Not (BaptismRegisterCompliantByCanon112p3Latin c)) := unrecorded_effective_transfer_violates_register_duty c t effect omission
#print axioms worker1_c112_whole_duty_survives_omission

-- CIC:112:p1@CIC:112:whole:de_concordia_2016
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p1_actual_baptism_before_ground (c : ChurchTransferCase) (_ground : TransferByCanon112p1 c) : And (c.baptismOf c.baptism c.person) (c.baptizedAt.tick <= c.groundAt.tick) := ⟨c.actualBaptism,c.afterBaptism⟩
#print axioms worker1_c112p1_actual_baptism_before_ground
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p1_no_ground_from_name_alone (c : ChurchTransferCase) (absent : Not (IdentifiedRouteByCanon112p1 c)) : Not (TransferByCanon112p1 c) := fun h => absent ((canon112p1_transfer_iff_identified_route c).1 h)
#print axioms worker1_c112p1_no_ground_from_name_alone

-- CIC:112:p1@reconciled
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p1_distinct_target (c : ChurchTransferCase) (_route : TransferByCanon112p1 c) : And (Ne c.currentChurch c.targetChurch) (c.isSuiIuris c.targetChurch) := ⟨c.differentChurch,c.targetSuiIuris⟩
#print axioms worker1_c112_archive_p1_distinct_target

-- CIC:112:p1i1@CIC:112:whole:de_concordia_2016
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p1i1_not_obtained_blocks (c : ChurchTransferCase) (absent : forall act, Not (c.obtainedPermissionBy act c.person c.groundAt)) : Not (ApostolicPermissionRoute c) := by
  rintro ⟨act,_,_,_,obtained⟩
  exact absent act obtained
#print axioms worker1_c112p1i1_not_obtained_blocks

-- CIC:112:p1i1@reconciled
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p1i1_no_marriage_or_parent (c : ChurchTransferCase) a (_noMarriage : forall e s, Not (c.marriageOf e c.person s)) (_noParent : forall p, Not (c.parentOf p c.person)) (selected : c.apostolicPermission = some a) (permission : c.permissionFor a c.person c.targetChurch) (see : c.permissionFromSee a c.apostolicSee) (obtained : c.obtainedPermissionBy a c.person c.groundAt) : TransferByCanon112p1 c := apostolic_permission_identifies_person_and_target_church c a selected permission see obtained
#print axioms worker1_c112_archive_p1i1_no_marriage_or_parent

-- CIC:112:p1i2@CIC:112:whole:de_concordia_2016
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p1i2_return_before_exercise (c : ChurchTransferCase) spouse marriage act time ended now (prior : PriorTransferAt c now) (route : SpouseDeclarationRoute c spouse marriage act time) (endRecorded : c.marriageEndedAt marriage = some ended) (afterDeclaration : time.tick <= ended.tick) (afterDissolution : ended.tick <= now.tick) : MayReturnToLatinAfterMarriageByCanon112n2 c now := ⟨prior, spouse, marriage, act, time, ended, route, endRecorded, afterDeclaration, afterDissolution⟩
#print axioms worker1_c112p1i2_return_before_exercise

-- CIC:112:p1i2@reconciled
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p1i2_wrong_target_blocks (c : ChurchTransferCase) spouse marriage act time (different : Not (c.ascribedAt spouse c.targetChurch time)) : Not (SpouseDeclarationRoute c spouse marriage act time) := spouse_declaration_must_target_spouses_church c spouse marriage act time different
#print axioms worker1_c112_archive_p1i2_wrong_target_blocks
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p1i2_no_prior_blocks_return (c : ChurchTransferCase) now (absent : Not (PriorTransferAt c now)) : Not (MayReturnToLatinAfterMarriageByCanon112n2 c now) := fun h => absent h.1
#print axioms worker1_c112_archive_p1i2_no_prior_blocks_return

-- CIC:112:p1i3@CIC:112:whole:de_concordia_2016
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p1i3_no_underage_ground (c : ChurchTransferCase) (notUnder : Not (UnderFourteenAtGround c)) : And (Not (TransferredParentChildRoute c)) (Not (MixedMarriageChildRoute c)) := ⟨fun h => notUnder h.1, fun h => notUnder h.1⟩
#print axioms worker1_c112p1i3_no_underage_ground
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p1i3_return_without_declaration (c : ChurchTransferCase) now age (prior : PriorTransferAt c now) (child : TransferredParentChildRoute c) (recorded : c.facts.ageAt c.person now = some age) (fourteen : 14 <= age.completedYears) : MayReturnAtFourteenByCanon112n3 c now := ⟨prior, Or.inl child, age, recorded, fourteen⟩
#print axioms worker1_c112p1i3_return_without_declaration

-- CIC:112:p1i3@reconciled
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p1i3_child_not_married (c : ChurchTransferCase) age parent spouse marriage (_unmarried : forall e s, Not (c.marriageOf e c.person s)) (recorded : c.facts.ageAt c.person c.groundAt = some age) (under : age.completedYears < 14) (p : c.parentOf parent c.person) (distinct : Ne parent spouse) (actual : c.marriageOf marriage parent spouse) (mixed : c.mixedMarriage marriage) (ongoing : c.marriageConcludedOrOngoingAt marriage c.groundAt) (catholic : c.catholicParty parent) (transferred : c.parentLegitimatelyTransferred parent c.targetChurch c.groundAt) : TransferByCanon112p1 c := identified_under_fourteen_mixed_marriage_child_has_transfer_route c age parent spouse marriage recorded under p distinct actual mixed ongoing catholic transferred
#print axioms worker1_c112_archive_p1i3_child_not_married
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p1i3_age_return_not_early (c : ChurchTransferCase) now (under : forall age, c.facts.ageAt c.person now = some age -> age.completedYears < 14) : Not (MayReturnAtFourteenByCanon112n3 c now) := child_under_fourteen_cannot_use_fourteen_year_return_route c now under
#print axioms worker1_c112_archive_p1i3_age_return_not_early

-- CIC:112:p2@CIC:112:whole:de_concordia_2016
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p2_no_ground_no_effect (c : TransferDeclarationCase) t (practice : c.transfer.sacramentalPracticeIn c.transfer.person c.transfer.targetChurch c.transfer.groundAt) (absent : Not (TransferGroundByCanon112 c)) : Not (EffectByCanon112p3Latin c t) := practice_without_any_legal_ground_does_not_have_effect c t practice absent
#print axioms worker1_c112p2_no_ground_no_effect

-- CIC:112:p2@reconciled
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p2_practice_with_permission (c : ChurchTransferCase) (_practice : c.sacramentalPracticeIn c.person c.targetChurch c.groundAt) (permission : ApostolicPermissionRoute c) : TransferByCanon112p1 c := .apostolicPermission permission
#print axioms worker1_c112_archive_p2_practice_with_permission
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p2_no_ground (c : TransferDeclarationCase) t (practice : c.transfer.sacramentalPracticeIn c.transfer.person c.transfer.targetChurch c.transfer.groundAt) (absent : Not (TransferGroundByCanon112 c)) : Not (EffectByCanon112p3Latin c t) := practice_without_any_legal_ground_does_not_have_effect c t practice absent
#print axioms worker1_c112_archive_p2_no_ground

-- CIC:112:p3@CIC:112:whole:de_concordia_2016
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p3_one_witness (c : TransferDeclarationCase) (d : TransferDeclarationEvidence c.transfer) p (one : d.witnesses = [p]) : Not (OrdinaryDeclarationFormByCanon112p3 c d) := one_witness_does_not_meet_ordinary_declaration_form c d p one
#print axioms worker1_c112p3_one_witness
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p3_rescript_without_ordinary (c : TransferDeclarationCase) a t (_noOrdinary : c.ordinaryDeclaration = none) (ground : TransferGroundByCanon112 c) (rescript : ApplicableRescriptByCanon112p3 c a t) : EffectByCanon112p3Latin c t := .rescript a t ground rescript
#print axioms worker1_c112p3_rescript_without_ordinary
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112p3_missing_entry_duty (c : TransferDeclarationCase) t (effect : EffectByCanon112p3Latin c t) (missing : Not (c.enteredInBaptismRegister c.transfer.person c.transfer.baptism c.transfer.targetChurch t)) : And (BaptismRegisterDutyByCanon112p3Latin c) (Not (BaptismRegisterCompliantByCanon112p3Latin c)) := unrecorded_effective_transfer_violates_register_duty c t effect missing
#print axioms worker1_c112p3_missing_entry_duty

-- CIC:112:p3@reconciled
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p3_ordinary_no_applicable (c : TransferDeclarationCase) (d : TransferDeclarationEvidence c.transfer) (form : OrdinaryDeclarationFormByCanon112p3 c d) (noneApplicable : Not (Exists fun a => Exists fun t => ApplicableRescriptByCanon112p3 c a t)) : EffectByCanon112p3Latin c d.declaredAt := ordinary_declared_transfer_takes_effect_at_declaration c d form noneApplicable
#print axioms worker1_c112_archive_p3_ordinary_no_applicable
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p3_wrong_authority (c : TransferDeclarationCase) act t (wrong : Not (c.rescriptFromSee act c.transfer.apostolicSee)) : Not (ApplicableRescriptByCanon112p3 c act t) := fun h => wrong h.1
#print axioms worker1_c112_archive_p3_wrong_authority
open CanonLaw.Stage4.ChurchAscriptionTransfer in
theorem worker1_c112_archive_p3_register_duty (c : TransferDeclarationCase) t (effect : EffectByCanon112p3Latin c t) (missing : Not (c.enteredInBaptismRegister c.transfer.person c.transfer.baptism c.transfer.targetChurch t)) : BaptismRegisterDutyByCanon112p3Latin c := (unrecorded_effective_transfer_violates_register_duty c t effect missing).1
#print axioms worker1_c112_archive_p3_register_duty

-- CIC:113:p1@reconciled
open CanonLaw.Stage4.JuridicSubjectStatus in
theorem worker1_c113p1_distinct_both (m : ChurchIdentityModel) : And (Ne m.catholicChurch m.apostolicSee) (And (MoralPersonByCanon113p1 m m.catholicChurch) (MoralPersonByCanon113p1 m m.apostolicSee)) := ⟨m.distinctIdentities,church_and_see_have_separately_identified_moral_personality m⟩
#print axioms worker1_c113p1_distinct_both
open CanonLaw.Stage4.JuridicSubjectStatus in
theorem worker1_c113p1_no_third (m : ChurchIdentityModel) p (notChurch : Ne p m.catholicChurch) (notSee : Ne p m.apostolicSee) : Not (MoralPersonByCanon113p1 m p) := by
  intro h
  cases h with
  | church => exact notChurch rfl
  | see => exact notSee rfl
#print axioms worker1_c113p1_no_third

-- CIC:113:p2@reconciled
open CanonLaw.Stage4.JuridicSubjectStatus in
theorem worker1_c113p2_no_personality (m : ChurchSubjectModel) p r d (absent : Not (m.hasJuridicPersonality p)) : And (Not (JuridicSubjectRightByCanon113p2 m p r)) (Not (JuridicSubjectObligationByCanon113p2 m p d)) := ⟨fun h => absent h.1.2, fun h => absent h.1.2⟩
#print axioms worker1_c113p2_no_personality

-- CIC:114:p1@reconciled
open CanonLaw.Stage4.JuridicPersonPurpose in
theorem worker1_c114p1_purpose_alone_not_constitution (c : FormationCase) (_qualified : Canon114PurposeQualified c.purpose) (absent : Not (CanonLaw.Stage4.JuridicPersonPublicity.GrantedPersonalityByCanon116p2 c.grant c.grant.mission.entity.publicity)) : Not (ConstitutionGroundByCanon114p1 c) := fun h => absent h.2.2
#print axioms worker1_c114p1_purpose_alone_not_constitution
open CanonLaw.Stage4.JuridicPersonPurpose in
theorem worker1_c114p1_ground_requires_transcendent_purpose (c : FormationCase) (h : ConstitutionGroundByCanon114p1 c) : c.purpose.transcendsIndividualPurposes c.purpose.entity.identity c.purpose.purpose := h.1.2
#print axioms worker1_c114p1_ground_requires_transcendent_purpose

-- CIC:114:p2@reconciled
open CanonLaw.Stage4.JuridicPersonPurpose in
theorem worker1_c114p2_piety_without_mode (c : JuridicPurposeCase) (piety : c.workKind c.purpose .piety) (_noMode : forall mode, Not (c.workMode c.purpose mode)) : Canon114PurposeKind c := .piety piety
#print axioms worker1_c114p2_piety_without_mode
open CanonLaw.Stage4.JuridicPersonPurpose in
theorem worker1_c114p2_temporal_charity (c : JuridicPurposeCase) (charity : c.workKind c.purpose .charity) (temporal : c.workMode c.purpose .temporal) : Canon114PurposeKind c := charitable_spiritual_or_temporal_purpose_is_named_canon114_kind c .temporal charity temporal
#print axioms worker1_c114p2_temporal_charity

-- CIC:114:p3@reconciled
open CanonLaw.Stage4.JuridicPersonPurpose in
theorem worker1_c114p3_foreseen_unpossessed_blocks (c : FormationCase) (absent : forall means, Not (c.purpose.possessesMeans c.purpose.entity.identity means)) : Not (ConferableByCanon114p3 c) := by
  apply no_foreseen_efficient_means_blocks_canon114_conferral c
  rintro ⟨means, possessed, _⟩
  exact absent means possessed
#print axioms worker1_c114p3_foreseen_unpossessed_blocks
open CanonLaw.Stage4.JuridicPersonPurpose in
theorem worker1_c114p3_actual_conferral_without_means_noncompliant (c : FormationCase) (conferral : ActualCompetentConferralByCanon114p3 c) (noMeans : Not (HasForeseenEfficientMeans c.purpose)) : Not (ConferralCompliantByCanon114p3 c) := fun h => no_foreseen_efficient_means_blocks_canon114_conferral c noMeans (h conferral)
#print axioms worker1_c114p3_actual_conferral_without_means_noncompliant

-- CIC:115:p1@reconciled
open CanonLaw.Stage4.JuridicAggregates CanonLaw.Stage4.JuridicPersons in
theorem worker1_c115p1_exclusive_kind (e : Entity) : And (Or (e.kind = .persons) (e.kind = .things)) (Not (And (e.kind = .persons) (e.kind = .things))) := by
  constructor
  · exact juridic_entity_is_persons_or_things e
  · rintro ⟨p,t⟩
    have impossible : AggregateKind.persons = AggregateKind.things := p.symm.trans t
    cases impossible
#print axioms worker1_c115p1_exclusive_kind
#check CanonLaw.Stage4.JuridicPersons.AggregateKind

-- CIC:115:p2@reconciled
open CanonLaw.Stage4.JuridicAggregates in
theorem worker1_c115p2_governance_no_decisions (c : PersonsAggregateCase) (members : c.membersDetermineActionThroughDecisions) (lawful : c.governanceAccordingToLawAndStatutes) (_noAct : forall a, Not (c.determinesAggregateAction a)) : And (CollegialByCanon115p2 c) (Not (NoncollegialByCanon115p2 c)) := by
  have status : CollegialByCanon115p2 c := ⟨members, lawful⟩
  exact ⟨status, fun h => h.2 status⟩
#print axioms worker1_c115p2_governance_no_decisions
open CanonLaw.Stage4.JuridicAggregates in
theorem worker1_c115p2_two_initial_members (c : PersonsAggregateCase) (two : c.memberList.length <= 2) : Not (ConstitutablePersonsAggregateByCanon115p2 c) := persons_aggregate_with_two_members_cannot_be_constituted c two
#print axioms worker1_c115p2_two_initial_members

-- CIC:115:p3@reconciled
open CanonLaw.Stage4.JuridicAggregates in
theorem worker1_c115p3_bad_joint_director (c : ThingsAggregateCase) p (listed : p ∈ c.physicalDirectors) (notLawful : Not (c.directAccordingToLawAndStatutes (.physical p) c.entity.identity)) (noCollege : c.directingCollege = none) : Not (DirectedFoundationByCanon115p3 c) := by
  intro h
  cases h with
  | persons _ all => exact notLawful (all p listed)
  | college _ selected _ _ => rw [noCollege] at selected; cases selected
#print axioms worker1_c115p3_bad_joint_director
open CanonLaw.Stage4.JuridicAggregates in
theorem worker1_c115p3_singleton (c : ThingsAggregateCase) p (listed : c.physicalDirectors = [p]) (lawful : c.directAccordingToLawAndStatutes (.physical p) c.entity.identity) : DirectedFoundationByCanon115p3 c := identified_person_can_direct_things_aggregate c p listed lawful
#print axioms worker1_c115p3_singleton

-- CIC:116:p1@reconciled
open CanonLaw.Stage4.JuridicPersonPublicity CanonLaw.Stage4.JuridicPersons in
theorem worker1_c116p1_no_personality_no_classification (c : PublicMissionCase) (absent : Not (c.hasJuridicPersonality c.entity.identity)) : And (Not (ClassifiedByCanon116p1 c .publicEntity)) (Not (ClassifiedByCanon116p1 c .privateEntity)) := ⟨fun h => absent h.1, fun h => absent h.1⟩
#print axioms worker1_c116p1_no_personality_no_classification
open CanonLaw.Stage4.JuridicPersonPublicity in
theorem worker1_c116p1_mandate_without_exercise (c : PublicMissionCase) (personality : c.hasJuridicPersonality c.entity.identity) (qualified : QualifiesAsPublicByCanon116p1 c) : ClassifiedByCanon116p1 c .publicEntity := ⟨personality,.publicEntity qualified⟩
#print axioms worker1_c116p1_mandate_without_exercise

-- CIC:116:p2@reconciled
open CanonLaw.Stage4.JuridicPersonPublicity in
theorem worker1_c116p2_no_applicable_law_or_express_decree (c : PersonalityGrantCase) (noLaw : forall law, Not (c.lawApplicable law c.mission.entity.identity)) (noDecree : forall decree, Not (CompetentIssuerForEntity c decree)) : Not (GrantedPersonalityByCanon116p2 c .publicEntity) := by
  intro h
  cases h with
  | publicByLaw law _ _ applicable => exact noLaw law applicable
  | publicByDecree decree _ _ _ competent => exact noDecree decree competent
#print axioms worker1_c116p2_no_applicable_law_or_express_decree
open CanonLaw.Stage4.JuridicPersonPublicity in
theorem worker1_c116p2_private_requires_competence (c : PersonalityGrantCase) (h : GrantedPersonalityByCanon116p2 c .privateEntity) : Exists fun decree => And (c.specialDecree decree c.mission.entity.identity) (And (c.expresslyGrants decree c.mission.entity.identity) (CompetentIssuerForEntity c decree)) := private_personality_requires_express_special_decree c h
#print axioms worker1_c116p2_private_requires_competence

-- CIC:117:main@reconciled
open CanonLaw.Stage4.JuridicStatuteApproval in
theorem worker1_c117_future_approval_blocks (c : AcquisitionCase) (future : forall a t, c.approvalAt a = some t -> c.assessedAt.tick < t.tick) : Not (MayAcquirePersonalityUnderCanons116And117 c) := by
  apply unapproved_statutes_block_personality_acquisition c
  rintro ⟨a,_,t,_,recorded,prior,_⟩
  have late := future a t recorded
  omega
#print axioms worker1_c117_future_approval_blocks

-- CIC:118:main@reconciled
open CanonLaw.Stage4.SubjectAndRepresentation in
theorem worker1_c118_public_authorized_not_exercised (c : RepresentationCase) (pub : c.entity.publicity = .publicEntity) (personality : c.hasJuridicPersonality c.entity.identity) (status : c.recognizedPublicity c.entity.identity c.entity.publicity) (recognized : c.universalLawCompetence c.entity.identity c.actor c.act) (personal : Not (c.actsInNameOf c.act c.actor c.entity.identity)) : And (Canon118Representative c) (Not (Canon118ActsInName c)) := ⟨public_universal_law_representative c pub personality status recognized, fun h => personal h.2.1⟩
#print axioms worker1_c118_public_authorized_not_exercised
open CanonLaw.Stage4.SubjectAndRepresentation in
theorem worker1_c118_private_universal_not_statute (c : RepresentationCase) (priv : c.entity.publicity = .privateEntity) (univ : c.universalLawCompetence c.entity.identity c.actor c.act) (noStatute : Not (c.statuteCompetence c.entity.identity c.actor c.act)) : Not (Canon118ActsInName c) := private_universal_recognition_alone_insufficient c priv univ noStatute
#print axioms worker1_c118_private_universal_not_statute

-- CIC:119:main@reconciled
open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119_header_any_applicable_override (m : CollegialMeeting) w (applies : m.applicableLawOrStatute w m.college m.collegialAct) (changes : m.explicitlyChangesVotingRule w m.college m.collegialAct) : Not (DefaultCanon119RuleApplies m) := identified_contrary_rule_blocks_canon119_default m w applies changes
#print axioms worker1_c119_header_any_applicable_override
open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119_header_noncollegial_blocks_default (m : CollegialMeeting) (notCollegial : Not (m.isCollegialAct m.college m.collegialAct)) : Not (DefaultCanon119RuleApplies m) := fun h => notCollegial h.1
#print axioms worker1_c119_header_noncollegial_blocks_default

-- CIC:119:maini1@reconciled
open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119n1_first_wins_without_later_scrutiny_or_birth (c : ElectionCase) w (default : DefaultCanon119RuleApplies c.meeting) (q : QuorumByCanon119 c.meeting) (listed : w ∈ c.candidates) (majority : HasAbsoluteMajority (c.first.votesFor w) c.meeting.present.length) (_noSecond : Not (c.scrutinyHeld c.eventId 2 c.second.votes)) (_noBirth : forall p, Not (c.bornAt p (c.birthInstant p))) : ElectedByCanon119n1 c w := first_ballot_absolute_majority_elects_candidate c w default q listed majority
#print axioms worker1_c119n1_first_wins_without_later_scrutiny_or_birth
open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119n1_no_second_after_ineffective_first (c : ElectionCase) w (first : Indecisive c c.first) (noSecond : Not (c.scrutinyHeld c.eventId 2 c.second.votes)) : Not (ElectedByCanon119n1 c w) := by
  intro result
  cases result with
  | firstMajority _ _ listed majority => exact first w listed majority
  | secondMajority _ _ _ held _ _ => exact noSecond held
  | thirdHigher _ _ _ _ _ held _ _ _ => exact noSecond held
  | thirdTieOlder _ _ _ _ _ held _ _ _ _ _ _ => exact noSecond held
#print axioms worker1_c119n1_no_second_after_ineffective_first

-- CIC:119:maini2@reconciled
open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119n2_tie_permission_before_vote (c : OtherAffairCase) (default : DefaultCanon119RuleApplies c.meeting) (quorum : QuorumByCanon119 c.meeting) (tied : TwoEqualBallots c) (presider : c.presidesOver c.meeting.chair c.meeting.college c.meeting.collegialAct) (_noYes : Not (c.chairVotesYes c.chairTieBreak c.meeting.chair)) (_noNo : Not (c.chairVotesNo c.chairTieBreak c.meeting.chair)) : MayBreakTieByCanon119n2 c := ⟨default,quorum,tied,presider⟩
#print axioms worker1_c119n2_tie_permission_before_vote
open CanonLaw.Stage4.CollegialVoting in
theorem worker1_c119n2_unheld_second_blocks_tie (c : OtherAffairCase) (absent : Not (c.scrutinyHeld c.meeting.collegialAct 2 c.second)) : Not (MayBreakTieByCanon119n2 c) := fun h => absent h.2.2.1.2.2
#print axioms worker1_c119n2_unheld_second_blocks_tie
