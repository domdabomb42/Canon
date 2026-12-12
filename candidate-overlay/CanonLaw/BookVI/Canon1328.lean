import Std

namespace CanonLaw.BookVI.Canon1328

/- Canon 1328: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: completed-offence penalty does not bind. -/
def attemptNotCompletedPenalty (involuntaryNonCompletion : Bool) (noContraryLawOrPrecept : Bool) : Bool :=
  (involuntaryNonCompletion && noContraryLawOrPrecept)

/-- Sufficient local test: fixing noContraryLawOrPrecept = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem attemptNotCompletedPenalty_blocked (involuntaryNonCompletion : Bool) :
    attemptNotCompletedPenalty involuntaryNonCompletion false = false := by
  cases involuntaryNonCompletion <;> decide

/-- §2: penal remedy or penance route. -/
def incompleteOffenceRemedyGate (conductNaturallyLeadsToOffence : Bool) (spontaneouslyDesisted : Bool) : Bool :=
  (conductNaturallyLeadsToOffence && (!spontaneouslyDesisted))

/-- Sufficient local test: fixing spontaneouslyDesisted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incompleteOffenceRemedyGate_blocked (conductNaturallyLeadsToOffence : Bool) :
    incompleteOffenceRemedyGate conductNaturallyLeadsToOffence true = false := by
  cases conductNaturallyLeadsToOffence <;> decide

/-- §2: even voluntary desistance, lesser just penalty possible. -/
def seriousHarmLesserPenaltyRoute (incompleteOffence : Bool) (scandalOrSeriousHarmOrDanger : Bool) : Bool :=
  (incompleteOffence && scandalOrSeriousHarmOrDanger)

/-- Sufficient local test: fixing scandalOrSeriousHarmOrDanger = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seriousHarmLesserPenaltyRoute_blocked (incompleteOffence : Bool) :
    seriousHarmLesserPenaltyRoute incompleteOffence false = false := by
  cases incompleteOffence <;> decide

end CanonLaw.BookVI.Canon1328
