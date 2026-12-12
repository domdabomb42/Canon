import Std

namespace CanonLaw.BookI.Canon94

/- Canon 94: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann94-95_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: proper statute classification; supplied content assessment. -/
def statuteClassification (lawfullyEstablished : Bool) (aggregatePersonsOrThings : Bool) (definesPurposeStructureGovernanceOperation : Bool) : Bool :=
  (lawfullyEstablished && aggregatePersonsOrThings && definesPurposeStructureGovernanceOperation)

/-- Sufficient local test: fixing definesPurposeStructureGovernanceOperation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem statuteClassification_blocked (lawfullyEstablished : Bool) (aggregatePersonsOrThings : Bool) :
    statuteClassification lawfullyEstablished aggregatePersonsOrThings false = false := by
  cases lawfullyEstablished <;> cases aggregatePersonsOrThings <;> decide

/-- §2: only legitimate members of aggregate of persons. -/
def personsStatuteBinds (legitimateMember : Bool) : Bool :=
  legitimateMember

/-- §2: persons directing aggregate of things. -/
def thingsStatuteBinds (directsAggregate : Bool) : Bool :=
  directsAggregate

/-- §3: legislative statutory prescriptions subject to laws regime. -/
def legislativeRegime (legislativePower : Bool) (promulgated : Bool) : Bool :=
  (legislativePower && promulgated)

/-- Sufficient local test: fixing promulgated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legislativeRegime_blocked (legislativePower : Bool) :
    legislativeRegime legislativePower false = false := by
  cases legislativePower <;> decide

/-- §1: statutory content covers purpose, structure, governance and operation; not a decision on their adequacy. -/
def statutePurposeContent (properStatute : Bool) : Bool :=
  properStatute

end CanonLaw.BookI.Canon94
