import Std

namespace CanonLaw.BookII.Canon521

/- Canon 521: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: necessary order for validity, not full validity. -/
def pastorOrderValidityGate (presbyter : Bool) : Bool :=
  presbyter

/-- [p2] Suitability separate from priestly-order validity. -/
def pastorQualitiesGate (soundDoctrine : Bool) (goodMorals : Bool) (zeal : Bool) (requiredOtherQualities : Bool) : Bool :=
  (soundDoctrine && goodMorals && zeal && requiredOtherQualities)

/-- Sufficient local test: fixing requiredOtherQualities = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorQualitiesGate_blocked (soundDoctrine : Bool) (goodMorals : Bool) (zeal : Bool) :
    pastorQualitiesGate soundDoctrine goodMorals zeal false = false := by
  cases soundDoctrine <;> cases goodMorals <;> cases zeal <;> decide

/-- [p3] May include exam; no universal exam requirement. -/
def pastorSuitabilityEvidenceGate (suitabilityClearlyEvident : Bool) (bishopDeterminedMethod : Bool) : Bool :=
  (suitabilityClearlyEvident && bishopDeterminedMethod)

/-- Sufficient local test: fixing bishopDeterminedMethod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastorSuitabilityEvidenceGate_blocked (suitabilityClearlyEvident : Bool) :
    pastorSuitabilityEvidenceGate suitabilityClearlyEvident false = false := by
  cases suitabilityClearlyEvident <;> decide

end CanonLaw.BookII.Canon521
