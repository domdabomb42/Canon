import Std

namespace CanonLaw.BookII.Canon686

/- Canon 686: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2022 amended §1 and §2 reservation; verify date/version. -/
def ordinaryExclaustrationGate (perpetuallyProfessed : Bool) (supremeModerator : Bool) (councilConsent : Bool) (graveCause : Bool) (years : Nat) (isNun : Bool) (cleric : Bool) (localOrdinaryPriorConsent : Bool) : Bool :=
  (perpetuallyProfessed && supremeModerator && councilConsent && graveCause && (decide (years ≤ 5)) && (!isNun) && ((!cleric) || localOrdinaryPriorConsent))

/-- [p2] Reserved to Holy See. -/
def nunExclaustrationReserved (nun : Bool) (apostolicSeeGrant : Bool) : Bool :=
  (nun && apostolicSeeGrant)

/-- Sufficient local test: fixing apostolicSeeGrant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nunExclaustrationReserved_blocked (nun : Bool) :
    nunExclaustrationReserved nun false = false := by
  cases nun <;> decide

/-- [p3] Competent authority depends on institute right; not same as voluntary route. -/
def imposedExclaustrationGate (supremeModeratorPetition : Bool) (councilConsent : Bool) (graveCause : Bool) (equityCharity : Bool) (competentAuthority : Bool) : Bool :=
  (supremeModeratorPetition && councilConsent && graveCause && equityCharity && competentAuthority)

/-- Sufficient local test: fixing competentAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem imposedExclaustrationGate_blocked (supremeModeratorPetition : Bool) (councilConsent : Bool) (graveCause : Bool) (equityCharity : Bool) :
    imposedExclaustrationGate supremeModeratorPetition councilConsent graveCause equityCharity false = false := by
  cases supremeModeratorPetition <;> cases councilConsent <;> cases graveCause <;> cases equityCharity <;> decide

end CanonLaw.BookII.Canon686
