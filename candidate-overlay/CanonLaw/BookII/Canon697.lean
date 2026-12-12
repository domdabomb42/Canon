import Std

namespace CanonLaw.BookII.Canon697

/- Canon 697: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 2: second warning interval. -/
def secondWarningInterval (firstWarningIneffective : Bool) (elapsedDays : Nat) : Bool :=
  (firstWarningIneffective && (decide (elapsedDays ≥ 15)))

/-- [main] First warning after decision to commence process. -/
def firstDismissalWarningGate (majorSuperior : Bool) (councilHeard : Bool) (proofsCollected : Bool) (writtenOrTwoWitnesses : Bool) (explicitThreat : Bool) (groundsStated : Bool) (defenseOpportunity : Bool) : Bool :=
  (majorSuperior && councilHeard && proofsCollected && writtenOrTwoWitnesses && explicitThreat && groundsStated && defenseOpportunity)

/-- Sufficient local test: fixing defenseOpportunity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem firstDismissalWarningGate_blocked (majorSuperior : Bool) (councilHeard : Bool) (proofsCollected : Bool) (writtenOrTwoWitnesses : Bool) (explicitThreat : Bool) (groundsStated : Bool) :
    firstDismissalWarningGate majorSuperior councilHeard proofsCollected writtenOrTwoWitnesses explicitThreat groundsStated false = false := by
  cases majorSuperior <;> cases councilHeard <;> cases proofsCollected <;> cases writtenOrTwoWitnesses <;> cases explicitThreat <;> cases groundsStated <;> decide

/-- [main] Transmission only after final warning interval and required assessments. -/
def dismissalActsTransmissionGate (secondWarningIneffective : Bool) (councilFindsIncorrigibility : Bool) (defensesInsufficient : Bool) (elapsedDays : Nat) (signedActsAndResponses : Bool) : Bool :=
  (secondWarningIneffective && councilFindsIncorrigibility && defensesInsufficient && (decide (elapsedDays ≥ 15)) && signedActsAndResponses)

/-- [maini1] Gather or supplement evidence after council consultation. -/
def dismissalEvidenceCollectionDuty (majorSuperior : Bool) (dismissalProceedings : Bool) : Bool :=
  (majorSuperior && dismissalProceedings)

/-- Sufficient local test: fixing dismissalProceedings = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalEvidenceCollectionDuty_blocked (majorSuperior : Bool) :
    dismissalEvidenceCollectionDuty majorSuperior false = false := by
  cases majorSuperior <;> decide

end CanonLaw.BookII.Canon697
