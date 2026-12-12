import Std

namespace CanonLaw.BookII.Canon694

/- Canon 694: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2019 amended §1 n.3 ground; declaration and confirmation separate. -/
def absenceDismissalGround (illegitimateAbsence665 : Bool) (consecutiveMonths : Nat) : Bool :=
  (illegitimateAbsence665 && (decide (consecutiveMonths ≥ 12)))

/-- §§2–3: juridical establishment of absence dismissal. -/
def absenceDeclarationGate (groundEstablished : Bool) (majorSuperiorWithCouncil : Bool) (evidenceGathered : Bool) (confirmationByCompetentAuthority : Bool) : Bool :=
  (groundEstablished && majorSuperiorWithCouncil && evidenceGathered && confirmationByCompetentAuthority)

/-- Sufficient local test: fixing confirmationByCompetentAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absenceDeclarationGate_blocked (groundEstablished : Bool) (majorSuperiorWithCouncil : Bool) (evidenceGathered : Bool) :
    absenceDeclarationGate groundEstablished majorSuperiorWithCouncil evidenceGathered false = false := by
  cases groundEstablished <;> cases majorSuperiorWithCouncil <;> cases evidenceGathered <;> decide

/-- [p1i1] Ipso facto ground; juridical establishment separate. -/
def notoriousDefectionDismissalGround (religious : Bool) (notoriousDefectionCatholicFaith : Bool) : Bool :=
  (religious && notoriousDefectionCatholicFaith)

/-- Sufficient local test: fixing notoriousDefectionCatholicFaith = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem notoriousDefectionDismissalGround_blocked (religious : Bool) :
    notoriousDefectionDismissalGround religious false = false := by
  cases religious <;> decide

/-- [p1i2] Includes civil-only attempt. -/
def marriageAttemptDismissalGround (religious : Bool) (contractedOrAttemptedMarriage : Bool) : Bool :=
  (religious && contractedOrAttemptedMarriage)

/-- Sufficient local test: fixing contractedOrAttemptedMarriage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageAttemptDismissalGround_blocked (religious : Bool) :
    marriageAttemptDismissalGround religious false = false := by
  cases religious <;> decide

/-- [p2] Declaration for juridical establishment. -/
def ipsoFactoDeclarationDuty (groundEstablished : Bool) (majorSuperiorWithCouncil : Bool) (evidenceGathered : Bool) : Bool :=
  (groundEstablished && majorSuperiorWithCouncil && evidenceGathered)

/-- Sufficient local test: fixing evidenceGathered = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ipsoFactoDeclarationDuty_blocked (groundEstablished : Bool) (majorSuperiorWithCouncil : Bool) :
    ipsoFactoDeclarationDuty groundEstablished majorSuperiorWithCouncil false = false := by
  cases groundEstablished <;> cases majorSuperiorWithCouncil <;> decide

/-- [p3] Confirmation required for absence route; authority depends on institute right. -/
def absenceConfirmationGate (absenceGround : Bool) (declarationConfirmedByHolySeeOrPrincipalSeeBishop : Bool) : Bool :=
  (absenceGround && declarationConfirmedByHolySeeOrPrincipalSeeBishop)

/-- Sufficient local test: fixing declarationConfirmedByHolySeeOrPrincipalSeeBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absenceConfirmationGate_blocked (absenceGround : Bool) :
    absenceConfirmationGate absenceGround false = false := by
  cases absenceGround <;> decide

/-- [p1] Listed grounds for ipso facto dismissal; absence route requires legal establishment and attention to untraceability; no substitution for §§2–3. -/
def automaticReligiousDismissalGround (notoriousDefection : Bool) (marriageOrAttempt : Bool) (illegitimateAbsence665 : Bool) (months : Nat) : Bool :=
  (notoriousDefection || marriageOrAttempt || (illegitimateAbsence665 && (decide (months ≥ 12))))

end CanonLaw.BookII.Canon694
