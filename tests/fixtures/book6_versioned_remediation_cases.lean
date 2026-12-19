import CanonLaw.Stage4.PenalLaw

open CanonLaw.Stage4.PenalLaw

def original1386GiftFacts : OriginalEcclesiasticalBriberyByCanon1386 :=
  { giftOrPromiseOffered := true
    recipientExercisesEcclesiasticalOffice := true
    purposeIsIllicitActOrOmission := true
    giftOrPromiseAccepted := true }

example : OriginalBriberyOfferByCanon1386 original1386GiftFacts :=
  by simp [OriginalBriberyOfferByCanon1386, original1386GiftFacts]

example : OriginalBriberyConsequenceByCanon1386 original1386GiftFacts :=
  canon1386_1983_illicit_office_gift_or_promise_has_penalty_route
    original1386GiftFacts (by simp [OriginalBriberyOfferByCanon1386, original1386GiftFacts])

def original1386NonIllicitPurpose : OriginalEcclesiasticalBriberyByCanon1386 :=
  { original1386GiftFacts with purposeIsIllicitActOrOmission := false }

example : Not (OriginalBriberyOfferByCanon1386 original1386NonIllicitPurpose) :=
  by simp [OriginalBriberyOfferByCanon1386, original1386NonIllicitPurpose, original1386GiftFacts]

def original1387SolicitationFacts : OriginalConfessionalSolicitationByCanon1387 :=
  { actorIsPriest := true
    duringOrOnOccasionOrPretextOfConfession := true
    solicitsPenitentToSinAgainstSixthCommandment := true }

def original1387GravityAssessment : OriginalSolicitationGravityAssessmentByCanon1387 :=
  { selectedPenalty := .suspension
    selectionFollowsDelictGravity := true }

example : OriginalSolicitationOffenseByCanon1387 original1387SolicitationFacts :=
  by simp [OriginalSolicitationOffenseByCanon1387, original1387SolicitationFacts]

example : OriginalSolicitationPenaltyConsequenceByCanon1387
    original1387SolicitationFacts .suspension :=
  canon1387_1983_solicitation_has_gravity_selected_penalty_route
    original1387SolicitationFacts
    (by simp [OriginalSolicitationOffenseByCanon1387, original1387SolicitationFacts])
    original1387GravityAssessment rfl

example : OriginalSolicitationDismissalConsequenceByCanon1387
    original1387SolicitationFacts :=
  canon1387_1983_graver_solicitation_case_requires_clerical_dismissal
    original1387SolicitationFacts
    (by simp [OriginalSolicitationOffenseByCanon1387, original1387SolicitationFacts]) true rfl

def original1388DirectSealFacts : OriginalConfessionalSealOffenseByCanon1388 :=
  { actorIsConfessor := true
    directlyViolatesSacramentalSeal := true
    indirectlyViolatesSacramentalSeal := false
    isInterpreterOrCanon983p2Person := false
    violatesConfessionalSecret := false }

example : OriginalSealConsequenceByCanon1388p1 original1388DirectSealFacts
    .lataeSententiaeExcommunicationReservedToApostolicSee :=
  canon1388p1_1983_direct_seal_violation_has_reserved_excommunication_route
    original1388DirectSealFacts
    (by simp [OriginalDirectSealViolationByCanon1388p1, original1388DirectSealFacts])

def original1388IndirectSealFacts : OriginalConfessionalSealOffenseByCanon1388 :=
  { original1388DirectSealFacts with
    directlyViolatesSacramentalSeal := false
    indirectlyViolatesSacramentalSeal := true }

example : OriginalSealConsequenceByCanon1388p1 original1388IndirectSealFacts
    .gravityBasedPenalty :=
  canon1388p1_1983_indirect_seal_violation_has_gravity_based_penalty_route
    original1388IndirectSealFacts
    (by simp [OriginalIndirectSealViolationByCanon1388p1, original1388IndirectSealFacts,
      original1388DirectSealFacts]) true rfl

def original1388SecretFacts : OriginalConfessionalSealOffenseByCanon1388 :=
  { original1388DirectSealFacts with
    isInterpreterOrCanon983p2Person := true
    violatesConfessionalSecret := true }

example : OriginalSecretViolationConsequenceByCanon1388p2 original1388SecretFacts
    .otherJustPenalty :=
  canon1388p2_1983_secret_violation_has_just_penalty_route
    original1388SecretFacts
    (by simp [OriginalSecretViolationByCanon1388p2, original1388SecretFacts,
      original1388DirectSealFacts])

example : OriginalSecretViolationConsequenceByCanon1388p2 original1388SecretFacts
    .excommunication :=
  canon1388p2_1983_secret_violation_allows_excommunication_or_other_just_penalty
    original1388SecretFacts
    (by simp [OriginalSecretViolationByCanon1388p2, original1388SecretFacts,
      original1388DirectSealFacts])

def original1392CommerceFacts : OriginalClericalCommerceByCanon1392 :=
  { actorIsClericOrReligious := true
    engagesInTradeOrCommerce := true
    contraryToCanonicalPrescriptions := true }

example : OriginalCommerceConsequenceByCanon1392 original1392CommerceFacts :=
  canon1392_1983_prohibited_clerical_commerce_has_gravity_based_penalty_route
    original1392CommerceFacts
    (by simp [OriginalCommerceOffenseByCanon1392, original1392CommerceFacts]) true rfl

def original1392PermittedCommerceFacts : OriginalClericalCommerceByCanon1392 :=
  { original1392CommerceFacts with contraryToCanonicalPrescriptions := false }

example : Not (OriginalCommerceOffenseByCanon1392 original1392PermittedCommerceFacts) :=
  by simp [OriginalCommerceOffenseByCanon1392, original1392PermittedCommerceFacts,
    original1392CommerceFacts]
