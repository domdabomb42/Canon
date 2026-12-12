import Std

namespace CanonLaw.BookI.Canon115

/- Canon 115: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: minimum size at constitution of aggregate of persons; not continued existence threshold. -/
def aggregateSizeGate (members : Nat) : Bool :=
  (decide (members ≥ 3))

/-- §2: collegial classification for qualifying aggregate of persons. -/
def collegialClassification (participatesInDecisions : Bool) (accordingToLawAndStatutes : Bool) : Bool :=
  (participatesInDecisions && accordingToLawAndStatutes)

/-- Sufficient local test: fixing accordingToLawAndStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem collegialClassification_blocked (participatesInDecisions : Bool) :
    collegialClassification participatesInDecisions false = false := by
  cases participatesInDecisions <;> decide

/-- §1: juridic persons in scope are aggregate types; classification of particular entity supplied. -/
def aggregateKindGate (aggregatePersons : Bool) (aggregateThings : Bool) : Bool :=
  (aggregatePersons || aggregateThings)

/-- Sufficient local test: fixing aggregateThings = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem aggregateKindGate_sufficient (aggregatePersons : Bool) :
    aggregateKindGate aggregatePersons true = true := by
  cases aggregatePersons <;> decide

/-- §3: autonomous foundation composition and governance. -/
def foundationGovernanceGate (aggregateThings : Bool) (goodsSpiritualOrMaterial : Bool) (governedByPersonsOrCollege : Bool) (lawfulStatutoryGovernance : Bool) : Bool :=
  (aggregateThings && goodsSpiritualOrMaterial && governedByPersonsOrCollege && lawfulStatutoryGovernance)

/-- Sufficient local test: fixing lawfulStatutoryGovernance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem foundationGovernanceGate_blocked (aggregateThings : Bool) (goodsSpiritualOrMaterial : Bool) (governedByPersonsOrCollege : Bool) :
    foundationGovernanceGate aggregateThings goodsSpiritualOrMaterial governedByPersonsOrCollege false = false := by
  cases aggregateThings <;> cases goodsSpiritualOrMaterial <;> cases governedByPersonsOrCollege <;> decide

end CanonLaw.BookI.Canon115
