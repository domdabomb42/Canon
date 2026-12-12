import Std

namespace CanonLaw.BookVI.Canon1323

/- Canon 1323: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: under sixteen exempt from penalty. -/
def ageExemption (completedYears : Nat) : Bool :=
  (decide (completedYears < 16))

/-- Item 4: exemption and exclusions. -/
def fearNecessityExemption (graveFearOrNecessityOrGraveInconvenience : Bool) (notIntrinsicallyEvil : Bool) (notHarmfulToSouls : Bool) : Bool :=
  (graveFearOrNecessityOrGraveInconvenience && notIntrinsicallyEvil && notHarmfulToSouls)

/-- Sufficient local test: fixing notHarmfulToSouls = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fearNecessityExemption_blocked (graveFearOrNecessityOrGraveInconvenience : Bool) (notIntrinsicallyEvil : Bool) :
    fearNecessityExemption graveFearOrNecessityOrGraveInconvenience notIntrinsicallyEvil false = false := by
  cases graveFearOrNecessityOrGraveInconvenience <;> cases notIntrinsicallyEvil <;> decide

/-- n.2 read with c.1325; ignorance of violation, not just attached penalty. -/
def faultlessIgnoranceExemption (ignorantOrInadvertentOrErroneousAboutViolation : Bool) (faultless : Bool) (disqualifiedIgnorance : Bool) : Bool :=
  (ignorantOrInadvertentOrErroneousAboutViolation && faultless && (!disqualifiedIgnorance))

/-- Sufficient local test: fixing disqualifiedIgnorance = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem faultlessIgnoranceExemption_blocked (ignorantOrInadvertentOrErroneousAboutViolation : Bool) (faultless : Bool) :
    faultlessIgnoranceExemption ignorantOrInadvertentOrErroneousAboutViolation faultless true = false := by
  cases ignorantOrInadvertentOrErroneousAboutViolation <;> cases faultless <;> decide

/-- n.3: alternative force or unavoidable/unforeseeable accident routes. -/
def forceOrAccidentExemption (physicalForce : Bool) (accident : Bool) (unforeseeable : Bool) (unavoidableIfForeseen : Bool) : Bool :=
  (physicalForce || (accident && (unforeseeable || unavoidableIfForeseen)))

/-- Sufficient local test: fixing physicalForce = false, accident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem forceOrAccidentExemption_blocked (unforeseeable : Bool) (unavoidableIfForeseen : Bool) :
    forceOrAccidentExemption false false unforeseeable unavoidableIfForeseen = false := by
  cases unforeseeable <;> cases unavoidableIfForeseen <;> decide

/-- Sufficient local test: fixing physicalForce = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem forceOrAccidentExemption_sufficient (accident : Bool) (unforeseeable : Bool) (unavoidableIfForeseen : Bool) :
    forceOrAccidentExemption true accident unforeseeable unavoidableIfForeseen = true := by
  cases accident <;> cases unforeseeable <;> cases unavoidableIfForeseen <;> decide

/-- n.5: own or another's defense; moderation necessary. -/
def moderateDefenseExemption (lawfulDefense : Bool) (unjustAggressor : Bool) (dueModeration : Bool) : Bool :=
  (lawfulDefense && unjustAggressor && dueModeration)

/-- Sufficient local test: fixing dueModeration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem moderateDefenseExemption_blocked (lawfulDefense : Bool) (unjustAggressor : Bool) :
    moderateDefenseExemption lawfulDefense unjustAggressor false = false := by
  cases lawfulDefense <;> cases unjustAggressor <;> decide

/-- n.6: exceptions linked to 1324 §1 n.2 and 1326 §1 n.4. -/
def reasonLossExemption (lackedReason : Bool) (culpableDisturbance : Bool) (deliberatelyInducedForOffenceOrExcuse : Bool) : Bool :=
  (lackedReason && (!culpableDisturbance) && (!deliberatelyInducedForOffenceOrExcuse))

/-- Sufficient local test: fixing deliberatelyInducedForOffenceOrExcuse = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reasonLossExemption_blocked (lackedReason : Bool) (culpableDisturbance : Bool) :
    reasonLossExemption lackedReason culpableDisturbance true = false := by
  cases lackedReason <;> cases culpableDisturbance <;> decide

/-- n.7: faultless error about qualifying circumstances. -/
def faultlessPutativeExemption (believedCircumstance4Or5 : Bool) (faultless : Bool) (disqualifiedIgnorance : Bool) : Bool :=
  (believedCircumstance4Or5 && faultless && (!disqualifiedIgnorance))

/-- Sufficient local test: fixing disqualifiedIgnorance = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem faultlessPutativeExemption_blocked (believedCircumstance4Or5 : Bool) (faultless : Bool) :
    faultlessPutativeExemption believedCircumstance4Or5 faultless true = false := by
  cases believedCircumstance4Or5 <;> cases faultless <;> decide

end CanonLaw.BookVI.Canon1323
