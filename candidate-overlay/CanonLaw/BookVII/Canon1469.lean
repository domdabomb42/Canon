import Std

namespace CanonLaw.BookVII.Canon1469

/- Canon 1469: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: outside-territory evidence collection. -/
def externalProofCollectionGate (justCause : Bool) (partiesHeard : Bool) (destinationBishopPermission : Bool) (designatedLocation : Bool) : Bool :=
  (justCause && partiesHeard && destinationBishopPermission && designatedLocation)

/-- Sufficient local test: fixing designatedLocation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalProofCollectionGate_blocked (justCause : Bool) (partiesHeard : Bool) (destinationBishopPermission : Bool) :
    externalProofCollectionGate justCause partiesHeard destinationBishopPermission false = false := by
  cases justCause <;> cases partiesHeard <;> cases destinationBishopPermission <;> decide

/-- p1: May act outside territory; inform diocesan bishop. -/
def expelledJudgeExternalJurisdiction (judge : Bool) (expelledOrImpeded : Bool) : Bool :=
  (judge && expelledOrImpeded)

/-- Sufficient local test: fixing expelledOrImpeded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expelledJudgeExternalJurisdiction_blocked (judge : Bool) :
    expelledJudgeExternalJurisdiction judge false = false := by
  cases judge <;> decide

end CanonLaw.BookVII.Canon1469
