import Std

namespace CanonLaw.BookII.Canon723

/- Canon 723: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: initial temporary term. -/
def temporaryIncorporationMinimum (years : Nat) : Bool :=
  (decide (years ≥ 5))

/-- [p3] Perpetual or definitive admission; definitive temporary bonds renewed. -/
def secularPerpetualDefinitiveAdmissionDuty (temporaryIncorporationTermEnded : Bool) (suitable : Bool) : Bool :=
  (temporaryIncorporationTermEnded && suitable)

/-- Sufficient local test: fixing suitable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularPerpetualDefinitiveAdmissionDuty_blocked (temporaryIncorporationTermEnded : Bool) :
    secularPerpetualDefinitiveAdmissionDuty temporaryIncorporationTermEnded false = false := by
  cases temporaryIncorporationTermEnded <;> decide

/-- [p4] Equivalent only for specified juridic effects. -/
def definitivePerpetualEquivalence (definitiveIncorporation : Bool) (juridicEffectSpecifiedInConstitutions : Bool) : Bool :=
  (definitiveIncorporation && juridicEffectSpecifiedInConstitutions)

/-- Sufficient local test: fixing juridicEffectSpecifiedInConstitutions = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem definitivePerpetualEquivalence_blocked (definitiveIncorporation : Bool) :
    definitivePerpetualEquivalence definitiveIncorporation false = false := by
  cases definitiveIncorporation <;> decide

/-- [p1] Suitable candidate assumes three counsels with sacred bond or leaves. -/
def initialProbationCompletionRoute (initialProbationCompleted : Bool) (judgedSuitable : Bool) (sacredCounselsBondAssumed : Bool) : Bool :=
  (initialProbationCompleted && judgedSuitable && sacredCounselsBondAssumed)

/-- Sufficient local test: fixing sacredCounselsBondAssumed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem initialProbationCompletionRoute_blocked (initialProbationCompleted : Bool) (judgedSuitable : Bool) :
    initialProbationCompletionRoute initialProbationCompleted judgedSuitable false = false := by
  cases initialProbationCompleted <;> cases judgedSuitable <;> decide

end CanonLaw.BookII.Canon723
