import Std

namespace CanonLaw.BookI.Canon5

/- Canon 5: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann1-6_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: suppresses and bars revival of an existing contrary custom expressly rejected by the Code. -/
def absoluteSuppression (prior : Bool) (contrary : Bool) (reprobated : Bool) : Bool :=
  (prior && contrary && reprobated)

/-- Sufficient local test: fixing reprobated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absoluteSuppression_blocked (prior : Bool) (contrary : Bool) :
    absoluteSuppression prior contrary false = false := by
  cases prior <;> cases contrary <;> decide

/-- §1: eligibility for tolerance, not an entitlement to it; ordinary's judgment supplied. -/
def eligibleForTolerance (prior : Bool) (contrary : Bool) (reprobated : Bool) (expressOther : Bool) (centenary : Bool) (immemorial : Bool) (cannotRemove : Bool) : Bool :=
  (prior && contrary && (!reprobated) && (!expressOther) && (centenary || immemorial) && cannotRemove)

/-- Sufficient local test: fixing cannotRemove = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem eligibleForTolerance_blocked (prior : Bool) (contrary : Bool) (reprobated : Bool) (expressOther : Bool) (centenary : Bool) (immemorial : Bool) :
    eligibleForTolerance prior contrary reprobated expressOther centenary immemorial false = false := by
  cases prior <;> cases contrary <;> cases reprobated <;> cases expressOther <;> cases centenary <;> cases immemorial <;> decide

/-- §1: default suppression outside express provision and centenary/immemorial categories; status of non-tolerated old customs not decided. -/
def ordinarySuppression (prior : Bool) (contrary : Bool) (reprobated : Bool) (expressOther : Bool) (centenary : Bool) (immemorial : Bool) : Bool :=
  (prior && contrary && (!reprobated) && (!expressOther) && (!(centenary || immemorial)))

/-- Sufficient local test: fixing immemorial = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinarySuppression_blocked (prior : Bool) (contrary : Bool) (reprobated : Bool) (expressOther : Bool) (centenary : Bool) :
    ordinarySuppression prior contrary reprobated expressOther centenary true = false := by
  cases prior <;> cases contrary <;> cases reprobated <;> cases expressOther <;> cases centenary <;> decide

/-- §2: existing praeter-legem custom is preserved; classify relation to law consistently. -/
def preservedBeyondLaw (prior : Bool) (beyondLaw : Bool) : Bool :=
  (prior && beyondLaw)

/-- Sufficient local test: fixing beyondLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preservedBeyondLaw_blocked (prior : Bool) :
    preservedBeyondLaw prior false = false := by
  cases prior <;> decide

/-- §1: working reading of ordinary suppression including an old custom that the ordinary can remove; absence of tolerance is not the same as absolute reprobation. -/
def ordinarySuppressionExceptTolerable (prior : Bool) (contrary : Bool) (reprobated : Bool) (expressOther : Bool) (centenary : Bool) (immemorial : Bool) (ordinaryFindsCannotRemove : Bool) : Bool :=
  (prior && contrary && (!reprobated) && (!expressOther) && (!((centenary || immemorial) && ordinaryFindsCannotRemove)))

/-- Sufficient local test: fixing expressOther = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinarySuppressionExceptTolerable_blocked (prior : Bool) (contrary : Bool) (reprobated : Bool) (centenary : Bool) (immemorial : Bool) (ordinaryFindsCannotRemove : Bool) :
    ordinarySuppressionExceptTolerable prior contrary reprobated true centenary immemorial ordinaryFindsCannotRemove = false := by
  cases prior <;> cases contrary <;> cases reprobated <;> cases centenary <;> cases immemorial <;> cases ordinaryFindsCannotRemove <;> decide

/-- §1: distinct legal consequence of absolute suppression; no revival under transitional rule. -/
def futureRevivalBar (prior : Bool) (contrary : Bool) (reprobated : Bool) : Bool :=
  (prior && contrary && reprobated)

/-- Sufficient local test: fixing reprobated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem futureRevivalBar_blocked (prior : Bool) (contrary : Bool) :
    futureRevivalBar prior contrary false = false := by
  cases prior <;> cases contrary <;> decide

end CanonLaw.BookI.Canon5
