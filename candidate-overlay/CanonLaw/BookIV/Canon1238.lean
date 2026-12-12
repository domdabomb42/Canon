import Std

namespace CanonLaw.BookIV.Canon1238

/- Canon 1238: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: relegation alone does not remove altar status. -/
def altarStatusNotLostByRelegation (altarDedicatedOrBlessed : Bool) (churchRelegated : Bool) (noIndependentStatusLoss : Bool) : Bool :=
  (altarDedicatedOrBlessed && churchRelegated && noIndependentStatusLoss)

/-- Sufficient local test: fixing noIndependentStatusLoss = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem altarStatusNotLostByRelegation_blocked (altarDedicatedOrBlessed : Bool) (churchRelegated : Bool) :
    altarStatusNotLostByRelegation altarDedicatedOrBlessed churchRelegated false = false := by
  cases altarDedicatedOrBlessed <;> cases churchRelegated <;> decide

/-- p1: Loss through conditions governing sacred places. -/
def altarStatusLossBy1212 (altar : Bool) (satisfies1212LossConditions : Bool) : Bool :=
  (altar && satisfies1212LossConditions)

/-- Sufficient local test: fixing satisfies1212LossConditions = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem altarStatusLossBy1212_blocked (altar : Bool) :
    altarStatusLossBy1212 altar false = false := by
  cases altar <;> decide

end CanonLaw.BookIV.Canon1238
