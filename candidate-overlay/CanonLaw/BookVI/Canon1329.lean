import Std

namespace CanonLaw.BookVI.Canon1329

/- Canon 1329: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: conditional accomplice route, general imputability remains. -/
def accompliceAutomaticPenaltyGate (automaticPenaltyForPrincipal : Bool) (indispensableAssistance : Bool) (penaltyApplicableToAccomplice : Bool) : Bool :=
  (automaticPenaltyForPrincipal && indispensableAssistance && penaltyApplicableToAccomplice)

/-- Sufficient local test: fixing penaltyApplicableToAccomplice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem accompliceAutomaticPenaltyGate_blocked (automaticPenaltyForPrincipal : Bool) (indispensableAssistance : Bool) :
    accompliceAutomaticPenaltyGate automaticPenaltyForPrincipal indispensableAssistance false = false := by
  cases automaticPenaltyForPrincipal <;> cases indispensableAssistance <;> decide

/-- §1: same or equal/lower gravity penalty; individual liability separately assessed. -/
def unnamedAccompliceImposedPenaltyRoute (sharedCriminalPlan : Bool) (unnamedAccomplice : Bool) (principalImposedPenalty : Bool) : Bool :=
  (sharedCriminalPlan && unnamedAccomplice && principalImposedPenalty)

/-- Sufficient local test: fixing principalImposedPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unnamedAccompliceImposedPenaltyRoute_blocked (sharedCriminalPlan : Bool) (unnamedAccomplice : Bool) :
    unnamedAccompliceImposedPenaltyRoute sharedCriminalPlan unnamedAccomplice false = false := by
  cases sharedCriminalPlan <;> cases unnamedAccomplice <;> decide

/-- §2: possible imposed response where automatic route fails; other requirements separate. -/
def unnamedAccompliceAlternativeImposedRoute (unnamedAccomplice : Bool) (principalAutomaticPenalty : Bool) (indispensableAssistance : Bool) (penaltyApplicableToAccomplice : Bool) : Bool :=
  (unnamedAccomplice && principalAutomaticPenalty && (!(indispensableAssistance && penaltyApplicableToAccomplice)))

/-- Sufficient local test: fixing principalAutomaticPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unnamedAccompliceAlternativeImposedRoute_blocked (unnamedAccomplice : Bool) (indispensableAssistance : Bool) (penaltyApplicableToAccomplice : Bool) :
    unnamedAccompliceAlternativeImposedRoute unnamedAccomplice false indispensableAssistance penaltyApplicableToAccomplice = false := by
  cases unnamedAccomplice <;> cases indispensableAssistance <;> cases penaltyApplicableToAccomplice <;> decide

/-- Sufficient local test: fixing unnamedAccomplice = true, principalAutomaticPenalty = true, penaltyApplicableToAccomplice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unnamedAccompliceAlternativeImposedRoute_sufficient (indispensableAssistance : Bool) :
    unnamedAccompliceAlternativeImposedRoute true true indispensableAssistance false = true := by
  cases indispensableAssistance <;> decide

end CanonLaw.BookVI.Canon1329
