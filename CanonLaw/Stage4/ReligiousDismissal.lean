import Std

/-! Source-specific conditional models for religious-member dismissal, cc.694–703.
The propositions expose clause conditions as explicit inputs; they do not decide
factual proof, imputability, proper-law content, or an individual case. -/
namespace CanonLaw.Stage4.ReligiousDismissal

def C694AutomaticGround (apostasy marriageAttempt illegitimateAbsence unlocatable : Prop)
    (monthsAbsent : Nat) : Prop :=
  apostasy ∨ marriageAttempt ∨ (illegitimateAbsence ∧ unlocatable ∧ 12 ≤ monthsAbsent)

theorem canon694p1_1983_ground_is_one_of_three_enumerated_routes
    (apostasy marriageAttempt illegitimateAbsence unlocatable : Prop) (monthsAbsent : Nat) :
    C694AutomaticGround apostasy marriageAttempt illegitimateAbsence unlocatable monthsAbsent ↔
      (apostasy ∨ marriageAttempt ∨ (illegitimateAbsence ∧ unlocatable ∧ 12 ≤ monthsAbsent)) := Iff.rfl
theorem canon694p1i1_notorious_defection_is_a_dismissal_ground (apostasy : Prop)
    (marriageAttempt illegitimateAbsence unlocatable : Prop) (monthsAbsent : Nat) :
    apostasy → C694AutomaticGround apostasy marriageAttempt illegitimateAbsence unlocatable monthsAbsent := Or.inl
theorem canon694p1i2_attempted_or_contracted_marriage_is_a_dismissal_ground
    (apostasy marriageAttempt illegitimateAbsence unlocatable : Prop) (monthsAbsent : Nat) :
    marriageAttempt → C694AutomaticGround apostasy marriageAttempt illegitimateAbsence unlocatable monthsAbsent :=
  fun h => Or.inr (Or.inl h)
theorem canon694p1i3_absence_ground_has_twelve_month_threshold
    (apostasy marriageAttempt illegitimateAbsence unlocatable : Prop) (monthsAbsent : Nat) :
    illegitimateAbsence ∧ unlocatable ∧ 12 ≤ monthsAbsent →
      C694AutomaticGround apostasy marriageAttempt illegitimateAbsence unlocatable monthsAbsent :=
  fun h => Or.inr (Or.inr h)

def C694Declaration (majorSuperior council proofs collectedDeclared : Prop) : Prop :=
  majorSuperior ∧ council ∧ proofs ∧ collectedDeclared
theorem canon694p2_declaration_includes_superior_council_and_collected_proofs
    (majorSuperior council proofs collectedDeclared : Prop) :
    C694Declaration majorSuperior council proofs collectedDeclared ↔
      (majorSuperior ∧ council ∧ proofs ∧ collectedDeclared) := Iff.rfl
def C694p3Confirmation (holySee diocesanRight chiefBishop : Prop) : Prop :=
  holySee ∨ (diocesanRight ∧ chiefBishop)
theorem canon694p3_confirmation_route_depends_on_institute_right
    (holySee diocesanRight chiefBishop : Prop) :
    C694p3Confirmation holySee diocesanRight chiefBishop ↔
      (holySee ∨ (diocesanRight ∧ chiefBishop)) := Iff.rfl

def C695MandatoryDismissal (offense1395 offense1397 offense1398 exceptionApplies
    offense1395p2or3 offense1398p1 notAbsolutelyNecessary otherMeansSuffice : Prop) : Prop :=
  (offense1395 ∨ offense1397 ∨ offense1398) ∧
    ¬ (exceptionApplies ∧ (offense1395p2or3 ∨ offense1398p1) ∧
      notAbsolutelyNecessary ∧ otherMeansSuffice)
theorem canon695p1_mandatory_grounds_and_narrow_exception_are_separate
    (offense1395 offense1397 offense1398 exceptionApplies offense1395p2or3 offense1398p1
      notAbsolutelyNecessary otherMeansSuffice : Prop) :
    C695MandatoryDismissal offense1395 offense1397 offense1398 exceptionApplies
      offense1395p2or3 offense1398p1 notAbsolutelyNecessary otherMeansSuffice ↔
      ((offense1395 ∨ offense1397 ∨ offense1398) ∧
       ¬ (exceptionApplies ∧ (offense1395p2or3 ∨ offense1398p1) ∧
         notAbsolutelyNecessary ∧ otherMeansSuffice)) := Iff.rfl
def C695DefenseProcess (factsProved imputabilityAssessed accusationCommunicated
    defenseAllowed actsSigned responsesSigned forwarded : Prop) : Prop :=
  factsProved ∧ imputabilityAssessed ∧ accusationCommunicated ∧ defenseAllowed ∧
    actsSigned ∧ responsesSigned ∧ forwarded
theorem canon695p2_process_preserves_imputability_defense_and_record_sequence
    (factsProved imputabilityAssessed accusationCommunicated defenseAllowed
      actsSigned responsesSigned forwarded : Prop) :
    C695DefenseProcess factsProved imputabilityAssessed accusationCommunicated
      defenseAllowed actsSigned responsesSigned forwarded ↔
      (factsProved ∧ imputabilityAssessed ∧ accusationCommunicated ∧ defenseAllowed ∧
       actsSigned ∧ responsesSigned ∧ forwarded) := Iff.rfl

def C696p1Ground (serious external imputable proven listedOrProperLawCause : Prop) : Prop :=
  serious ∧ external ∧ imputable ∧ proven ∧ listedOrProperLawCause
theorem canon696p1_other_ground_requires_serious_external_imputable_proven
    (serious external imputable proven listedOrProperLawCause : Prop) :
    C696p1Ground serious external imputable proven listedOrProperLawCause ↔
      (serious ∧ external ∧ imputable ∧ proven ∧ listedOrProperLawCause) := Iff.rfl
def C696p2TemporaryVowCause (temporaryVows properLawCause : Prop) : Prop :=
  temporaryVows ∧ properLawCause
theorem canon696p2_temporary_vow_route_depends_on_proper_law
    (temporaryVows properLawCause : Prop) :
    C696p2TemporaryVowCause temporaryVows properLawCause ↔
      (temporaryVows ∧ properLawCause) := Iff.rfl

def C697p1ProofCollection (processInitiated proofsCollectedOrCompleted : Prop) : Prop :=
  processInitiated → proofsCollectedOrCompleted
theorem canon697p1_initiated_process_requires_proofs_collected_or_completed
    (processInitiated proofsCollectedOrCompleted : Prop) :
    C697p1ProofCollection processInitiated proofsCollectedOrCompleted ↔
      (processInitiated → proofsCollectedOrCompleted) := Iff.rfl
def C697p2Warnings (firstWarning causeCommunicated threat defense firstIneffective
    secondWarning : Prop) (daysBetween : Nat) : Prop :=
  firstWarning ∧ causeCommunicated ∧ threat ∧ defense ∧
    (firstIneffective → secondWarning ∧ 15 ≤ daysBetween)
theorem canon697p2_warning_route_requires_cause_threat_defense_and_interval
    (firstWarning causeCommunicated threat defense firstIneffective secondWarning : Prop)
    (daysBetween : Nat) :
    C697p2Warnings firstWarning causeCommunicated threat defense firstIneffective
      secondWarning daysBetween ↔
      (firstWarning ∧ causeCommunicated ∧ threat ∧ defense ∧
       (firstIneffective → secondWarning ∧ 15 ≤ daysBetween)) := Iff.rfl
def C697p3Referral (secondIneffective councilFindsIncorrigibility defensesInsufficient : Prop)
    (daysAfterLastWarning : Nat) (actsForwarded : Prop) : Prop :=
  secondIneffective ∧ councilFindsIncorrigibility ∧ defensesInsufficient ∧
    15 ≤ daysAfterLastWarning ∧ actsForwarded
theorem canon697p3_referral_requires_second_failure_council_review_and_interval
    (secondIneffective councilFindsIncorrigibility defensesInsufficient : Prop)
    (daysAfterLastWarning : Nat) (actsForwarded : Prop) :
    C697p3Referral secondIneffective councilFindsIncorrigibility defensesInsufficient
      daysAfterLastWarning actsForwarded ↔
      (secondIneffective ∧ councilFindsIncorrigibility ∧ defensesInsufficient ∧
       15 ≤ daysAfterLastWarning ∧ actsForwarded) := Iff.rfl
def C698DefenseRight (dismissal695or696 communicatesOrDefends : Prop) : Prop :=
  dismissal695or696 → communicatesOrDefends
theorem canon698_direct_defense_route_survives_dismissal_process
    (dismissal695or696 communicatesOrDefends : Prop) :
    C698DefenseRight dismissal695or696 communicatesOrDefends ↔
      (dismissal695or696 → communicatesOrDefends) := Iff.rfl

def C699p1Decision (quorum : Nat) (reviewed secretBallotDecision reasonedDecree : Prop) : Prop :=
  4 ≤ quorum ∧ reviewed ∧ (secretBallotDecision → reasonedDecree)
theorem canon699p1_decision_requires_four_members_review_ballot_and_reasons
    (quorum : Nat) (reviewed secretBallotDecision reasonedDecree : Prop) :
    C699p1Decision quorum reviewed secretBallotDecision reasonedDecree ↔
      (4 ≤ quorum ∧ reviewed ∧ (secretBallotDecision → reasonedDecree)) := Iff.rfl
def C699p2ArchiveAuthority (selfGoverning615 actsReviewed bishopDecides : Prop) : Prop :=
  selfGoverning615 ∧ actsReviewed ∧ bishopDecides
theorem canon699p2_1983_selfgoverning_monastery_route_uses_diocesan_bishop
    (selfGoverning615 actsReviewed bishopDecides : Prop) :
    C699p2ArchiveAuthority selfGoverning615 actsReviewed bishopDecides ↔
      (selfGoverning615 ∧ actsReviewed ∧ bishopDecides) := Iff.rfl
def C699p2RevisedAuthority (selfGoverning615 majorSuperior councilConsents : Prop) : Prop :=
  selfGoverning615 ∧ majorSuperior ∧ councilConsents
theorem canon699p2_2022_route_uses_major_superior_and_council_consent
    (selfGoverning615 majorSuperior councilConsents : Prop) :
    C699p2RevisedAuthority selfGoverning615 majorSuperior councilConsents ↔
      (selfGoverning615 ∧ majorSuperior ∧ councilConsents) := Iff.rfl

def C700Recourse (notified rightIndicated : Prop) (days : Nat)
    (filedInTerm suspensive : Prop) (limit : Nat) : Prop :=
  notified ∧ rightIndicated ∧ days ≤ limit ∧ filedInTerm ∧ suspensive
def C700ArchiveRecourse (notified rightIndicated noCanon1734Petition : Prop)
    (days daysFiled : Nat) (filedInTerm suspensive : Prop) : Prop :=
  notified ∧ rightIndicated ∧ noCanon1734Petition ∧ days ≤ daysFiled ∧ filedInTerm ∧ suspensive
theorem canon700_1983_recoursal_term_is_thirty_days
    (notified rightIndicated noCanon1734Petition : Prop) (days : Nat)
    (filedInTerm suspensive : Prop) :
    C700ArchiveRecourse notified rightIndicated noCanon1734Petition days 30 filedInTerm suspensive ↔
      (notified ∧ rightIndicated ∧ noCanon1734Petition ∧ days ≤ 30 ∧ filedInTerm ∧ suspensive) := Iff.rfl
theorem canon700_2023_recoursal_term_is_ten_days
    (notified rightIndicated : Prop) (days : Nat) (filedInTerm suspensive : Prop) :
    C700Recourse notified rightIndicated days filedInTerm suspensive 10 ↔
      (notified ∧ rightIndicated ∧ days ≤ 10 ∧ filedInTerm ∧ suspensive) := Iff.rfl

def C701Effects (legitimateDismissal vowsCease professionEffectsCease cleric
    bishopReceives bishopPermits ordersExercisable : Prop) : Prop :=
  legitimateDismissal →
    (vowsCease ∧ professionEffectsCease ∧
      (cleric → (¬ bishopReceives ∧ ¬ bishopPermits → ¬ ordersExercisable)))
theorem canon701_legitimate_dismissal_separates_profession_effects_and_order_route
    (legitimateDismissal vowsCease professionEffectsCease cleric bishopReceives
      bishopPermits ordersExercisable : Prop) :
    C701Effects legitimateDismissal vowsCease professionEffectsCease cleric
      bishopReceives bishopPermits ordersExercisable ↔
      (legitimateDismissal →
        (vowsCease ∧ professionEffectsCease ∧
          (cleric → (¬ bishopReceives ∧ ¬ bishopPermits → ¬ ordersExercisable)))) := Iff.rfl
def C702p1NoWorkClaim (legitimateSeparation claimForWork : Prop) : Prop :=
  legitimateSeparation → ¬ claimForWork
theorem canon702p1_legitimate_separation_blocks_work_claim
    (legitimateSeparation claimForWork : Prop) :
    C702p1NoWorkClaim legitimateSeparation claimForWork ↔
      (legitimateSeparation → ¬ claimForWork) := Iff.rfl
def C702p2Equity (equityAndCharityObserved : Prop) : Prop := equityAndCharityObserved
theorem canon702p2_equity_and_charity_are_explicit_separation_conditions
    (equityAndCharityObserved : Prop) :
    C702p2Equity equityAndCharityObserved ↔ equityAndCharityObserved := Iff.rfl
def C703Removal (graveExternalScandalOrHarm immediate majorSuperiorRemoves dangerInDelay
    localSuperiorCouncilConsents localSuperiorRemoves : Prop) : Prop :=
  graveExternalScandalOrHarm ∧ immediate ∧
    (majorSuperiorRemoves ∨
      (dangerInDelay ∧ localSuperiorCouncilConsents ∧ localSuperiorRemoves))
theorem canon703_urgent_removal_keeps_superior_routes_and_local_consent_distinct
    (graveExternalScandalOrHarm immediate majorSuperiorRemoves dangerInDelay
      localSuperiorCouncilConsents localSuperiorRemoves : Prop) :
    C703Removal graveExternalScandalOrHarm immediate majorSuperiorRemoves dangerInDelay
      localSuperiorCouncilConsents localSuperiorRemoves ↔
      (graveExternalScandalOrHarm ∧ immediate ∧
       (majorSuperiorRemoves ∨
        (dangerInDelay ∧ localSuperiorCouncilConsents ∧ localSuperiorRemoves))) := Iff.rfl
def C703FollowUp (followUpNeeded processStarted apostolicReferral : Prop) : Prop :=
  followUpNeeded → (processStarted ∨ apostolicReferral)
theorem canon703_followup_is_dismissal_process_or_apostolic_referral
    (followUpNeeded processStarted apostolicReferral : Prop) :
    C703FollowUp followUpNeeded processStarted apostolicReferral ↔
      (followUpNeeded → (processStarted ∨ apostolicReferral)) := Iff.rfl

/- Canon 729 applies specified c.694 §1 and c.695 routes, while proper
constitutions specify other causes subject to the referenced procedure. -/
def C729SocietyDismissalRoute (c694GroundOneOrTwo c695Ground
    constitutionSpecifiesOtherCause procedure696to700Observed : Prop) : Prop :=
  c694GroundOneOrTwo ∨ c695Ground ∨
    (constitutionSpecifiesOtherCause ∧ procedure696to700Observed)
theorem canon729_dismissal_route_reuses_referenced_canons_and_proper_constitutions
    (c694GroundOneOrTwo c695Ground constitutionSpecifiesOtherCause
      procedure696to700Observed : Prop) :
    C729SocietyDismissalRoute c694GroundOneOrTwo c695Ground
      constitutionSpecifiesOtherCause procedure696to700Observed ↔
      (c694GroundOneOrTwo ∨ c695Ground ∨
       (constitutionSpecifiesOtherCause ∧ procedure696to700Observed)) := Iff.rfl

end CanonLaw.Stage4.ReligiousDismissal
