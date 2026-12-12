import Std

namespace CanonLaw.BookIV.Canon1146

/- Canon 1146: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Right to new marriage with Catholic under Pauline privilege. -/
def newCatholicMarriageGate (baptizedParty : Bool) (negativeAnswerOrLegitimateOmission : Bool) (laterUnjustDeparture : Bool) (otherRequirements : Bool) : Bool :=
  (baptizedParty && otherRequirements && (negativeAnswerOrLegitimateOmission || laterUnjustDeparture))

/-- Sufficient local test: fixing otherRequirements = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newCatholicMarriageGate_blocked (baptizedParty : Bool) (negativeAnswerOrLegitimateOmission : Bool) (laterUnjustDeparture : Bool) :
    newCatholicMarriageGate baptizedParty negativeAnswerOrLegitimateOmission laterUnjustDeparture false = false := by
  cases baptizedParty <;> cases negativeAnswerOrLegitimateOmission <;> cases laterUnjustDeparture <;> decide

/-- Sufficient local test: fixing baptizedParty = true, laterUnjustDeparture = true, otherRequirements = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newCatholicMarriageGate_sufficient (negativeAnswerOrLegitimateOmission : Bool) :
    newCatholicMarriageGate true negativeAnswerOrLegitimateOmission true true = true := by
  cases negativeAnswerOrLegitimateOmission <;> decide

/-- First route to new Catholic marriage. -/
def paulineNegativeOrOmittedRoute (baptizedParty : Bool) (negativeAnswer : Bool) (legitimatelyOmitted : Bool) (otherRequirementsMet : Bool) : Bool :=
  (baptizedParty && (negativeAnswer || legitimatelyOmitted) && otherRequirementsMet)

/-- Sufficient local test: fixing otherRequirementsMet = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem paulineNegativeOrOmittedRoute_blocked (baptizedParty : Bool) (negativeAnswer : Bool) (legitimatelyOmitted : Bool) :
    paulineNegativeOrOmittedRoute baptizedParty negativeAnswer legitimatelyOmitted false = false := by
  cases baptizedParty <;> cases negativeAnswer <;> cases legitimatelyOmitted <;> decide

/-- Sufficient local test: fixing baptizedParty = true, legitimatelyOmitted = true, otherRequirementsMet = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem paulineNegativeOrOmittedRoute_sufficient (negativeAnswer : Bool) :
    paulineNegativeOrOmittedRoute true negativeAnswer true true = true := by
  cases negativeAnswer <;> decide

/-- Second route regardless earlier interrogation, subject to 1144–1145. -/
def paulineSubsequentDepartureRoute (baptizedParty : Bool) (previouslyPeacefulWithoutOffense : Bool) (laterDeparture : Bool) (noJustCause : Bool) (requirements1144and1145Met : Bool) : Bool :=
  (baptizedParty && previouslyPeacefulWithoutOffense && laterDeparture && noJustCause && requirements1144and1145Met)

/-- Sufficient local test: fixing requirements1144and1145Met = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem paulineSubsequentDepartureRoute_blocked (baptizedParty : Bool) (previouslyPeacefulWithoutOffense : Bool) (laterDeparture : Bool) (noJustCause : Bool) :
    paulineSubsequentDepartureRoute baptizedParty previouslyPeacefulWithoutOffense laterDeparture noJustCause false = false := by
  cases baptizedParty <;> cases previouslyPeacefulWithoutOffense <;> cases laterDeparture <;> cases noJustCause <;> decide

end CanonLaw.BookIV.Canon1146
