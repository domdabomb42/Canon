import Std

namespace CanonLaw.BookV.Canon1279

/- Canon 1279: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: ordinary appoints suitable persons for three years. -/
def administratorAppointmentDuty (publicPerson : Bool) (noOwnAdministrators : Bool) : Bool :=
  (publicPerson && noOwnAdministrators)

/-- Sufficient local test: fixing noOwnAdministrators = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorAppointmentDuty_blocked (publicPerson : Bool) :
    administratorAppointmentDuty publicPerson false = false := by
  cases publicPerson <;> decide

/-- §1: default administrator designation; other laws and Ordinary intervention preserved. -/
def immediateGovernorAdministrationGate (immediateGovernor : Bool) (goodsOfGovernedPerson : Bool) (contraryParticularStatuteOrCustom : Bool) : Bool :=
  (immediateGovernor && goodsOfGovernedPerson && (!contraryParticularStatuteOrCustom))

/-- Sufficient local test: fixing contraryParticularStatuteOrCustom = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem immediateGovernorAdministrationGate_blocked (immediateGovernor : Bool) (goodsOfGovernedPerson : Bool) :
    immediateGovernorAdministrationGate immediateGovernor goodsOfGovernedPerson true = false := by
  cases immediateGovernor <;> cases goodsOfGovernedPerson <;> decide

/-- §1: Ordinary intervention in case of negligent administrator. -/
def ordinaryInterventionGate (ordinary : Bool) (administratorNegligence : Bool) : Bool :=
  (ordinary && administratorNegligence)

/-- Sufficient local test: fixing administratorNegligence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryInterventionGate_blocked (ordinary : Bool) :
    ordinaryInterventionGate ordinary false = false := by
  cases ordinary <;> decide

/-- §2: statutory term; may be appointed again. -/
def threeYearAdministratorTerm (appointedUnderParagraph2 : Bool) (years : Nat) : Bool :=
  (appointedUnderParagraph2 && (decide (years = 3)))

end CanonLaw.BookV.Canon1279
