import Std

namespace CanonLaw.BookIV.Canon913

/- Canon 913: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: child danger-of-death reception condition. -/
def childDeathAdmissionGate (child : Bool) (dangerOfDeath : Bool) (discernsBody : Bool) (reverence : Bool) : Bool :=
  (child && dangerOfDeath && discernsBody && reverence)

/-- Sufficient local test: fixing reverence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem childDeathAdmissionGate_blocked (child : Bool) (dangerOfDeath : Bool) (discernsBody : Bool) :
    childDeathAdmissionGate child dangerOfDeath discernsBody false = false := by
  cases child <;> cases dangerOfDeath <;> cases discernsBody <;> decide

/-- p1: Ordinary child preparation requirement. -/
def ordinaryChildCommunionPreparationGate (sufficientKnowledge : Bool) (carefulPreparation : Bool) (understandsAccordingToCapacity : Bool) (faithfulDevoutReception : Bool) : Bool :=
  (sufficientKnowledge && carefulPreparation && understandsAccordingToCapacity && faithfulDevoutReception)

/-- Sufficient local test: fixing faithfulDevoutReception = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryChildCommunionPreparationGate_blocked (sufficientKnowledge : Bool) (carefulPreparation : Bool) (understandsAccordingToCapacity : Bool) :
    ordinaryChildCommunionPreparationGate sufficientKnowledge carefulPreparation understandsAccordingToCapacity false = false := by
  cases sufficientKnowledge <;> cases carefulPreparation <;> cases understandsAccordingToCapacity <;> decide

end CanonLaw.BookIV.Canon913
