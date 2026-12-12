import Std

namespace CanonLaw.BookVI.Canon1370

/- Canon 1370: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: specific ground for reserved automatic excommunication. -/
def papalForceAutomaticExcommunicationGround (physicalForceAgainstRomanPontiff : Bool) : Bool :=
  physicalForceAgainstRomanPontiff

/-- Additional clerical sanction discretionary. -/
def papalForceClericalAdditionalPenaltyGate (physicalForceAgainstPope : Bool) (cleric : Bool) (gravityCallsForAdditional : Bool) : Bool :=
  (physicalForceAgainstPope && cleric && gravityCallsForAdditional)

/-- Sufficient local test: fixing gravityCallsForAdditional = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem papalForceClericalAdditionalPenaltyGate_blocked (physicalForceAgainstPope : Bool) (cleric : Bool) :
    papalForceClericalAdditionalPenaltyGate physicalForceAgainstPope cleric false = false := by
  cases physicalForceAgainstPope <;> cases cleric <;> decide

/-- Statutory automatic interdict ground. -/
def bishopForceInterdictGround (physicalForceAgainstBishop : Bool) : Bool :=
  physicalForceAgainstBishop

/-- Additional automatic suspension ground. -/
def bishopForceClericalSuspensionGround (physicalForceAgainstBishop : Bool) (cleric : Bool) : Bool :=
  (physicalForceAgainstBishop && cleric)

/-- Sufficient local test: fixing cleric = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopForceClericalSuspensionGround_blocked (physicalForceAgainstBishop : Bool) :
    bishopForceClericalSuspensionGround physicalForceAgainstBishop false = false := by
  cases physicalForceAgainstBishop <;> decide

/-- Just penalty ground with required contempt motive. -/
def contemptForceOffenceGround (physicalForceAgainstClericReligiousOrFaithful : Bool) (contemptForFaithChurchAuthorityOrMinistry : Bool) : Bool :=
  (physicalForceAgainstClericReligiousOrFaithful && contemptForFaithChurchAuthorityOrMinistry)

/-- Sufficient local test: fixing contemptForFaithChurchAuthorityOrMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contemptForceOffenceGround_blocked (physicalForceAgainstClericReligiousOrFaithful : Bool) :
    contemptForceOffenceGround physicalForceAgainstClericReligiousOrFaithful false = false := by
  cases physicalForceAgainstClericReligiousOrFaithful <;> decide

end CanonLaw.BookVI.Canon1370
