import Std

namespace CanonLaw.BookIV.Canon992

/- Canon 992: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Local object of indulgence distinct from guilt remission. -/
def indulgenceTemporalRemission (guiltAlreadyForgiven : Bool) (temporalPunishment : Bool) : Bool :=
  (guiltAlreadyForgiven && temporalPunishment)

/-- Sufficient local test: fixing temporalPunishment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem indulgenceTemporalRemission_blocked (guiltAlreadyForgiven : Bool) :
    indulgenceTemporalRemission guiltAlreadyForgiven false = false := by
  cases guiltAlreadyForgiven <;> decide

/-- Classification, not an autonomous determination of spiritual remission. -/
def indulgenceClassificationGate (guiltForgiven : Bool) (temporalPunishment : Bool) (properDisposition : Bool) (definedConditions : Bool) (churchAssistance : Bool) (treasuryApplied : Bool) : Bool :=
  (guiltForgiven && temporalPunishment && properDisposition && definedConditions && churchAssistance && treasuryApplied)

/-- Sufficient local test: fixing treasuryApplied = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem indulgenceClassificationGate_blocked (guiltForgiven : Bool) (temporalPunishment : Bool) (properDisposition : Bool) (definedConditions : Bool) (churchAssistance : Bool) :
    indulgenceClassificationGate guiltForgiven temporalPunishment properDisposition definedConditions churchAssistance false = false := by
  cases guiltForgiven <;> cases temporalPunishment <;> cases properDisposition <;> cases definedConditions <;> cases churchAssistance <;> decide

end CanonLaw.BookIV.Canon992
