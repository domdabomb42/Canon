import Std

namespace CanonLaw.BookIV.Canon930

/- Canon 930: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: local seated celebration exception; public celebration permission separate. -/
def seatedCelebrationGate (infirmOrElderly : Bool) (cannotStand : Bool) (ritesObserved : Bool) : Bool :=
  (infirmOrElderly && cannotStand && ritesObserved)

/-- Sufficient local test: fixing ritesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seatedCelebrationGate_blocked (infirmOrElderly : Bool) (cannotStand : Bool) :
    seatedCelebrationGate infirmOrElderly cannotStand false = false := by
  cases infirmOrElderly <;> cases cannotStand <;> decide

/-- p2: Accommodation for infirm priest, assistance when needed. -/
def infirmPriestApprovedTextGate (blindOrInfirm : Bool) (approvedMassText : Bool) (neededAssistanceProvided : Bool) : Bool :=
  (blindOrInfirm && approvedMassText && neededAssistanceProvided)

/-- Sufficient local test: fixing neededAssistanceProvided = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem infirmPriestApprovedTextGate_blocked (blindOrInfirm : Bool) (approvedMassText : Bool) :
    infirmPriestApprovedTextGate blindOrInfirm approvedMassText false = false := by
  cases blindOrInfirm <;> cases approvedMassText <;> decide

/-- Preserves permission for seated public celebration. -/
def publicSeatedCelebrationGate (infirmOrElderly : Bool) (cannotStand : Bool) (liturgicalNormsObserved : Bool) (beforePeople : Bool) (ordinaryPermission : Bool) : Bool :=
  (infirmOrElderly && cannotStand && liturgicalNormsObserved && ((!beforePeople) || ordinaryPermission))

/-- Sufficient local test: fixing liturgicalNormsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicSeatedCelebrationGate_blocked (infirmOrElderly : Bool) (cannotStand : Bool) (beforePeople : Bool) (ordinaryPermission : Bool) :
    publicSeatedCelebrationGate infirmOrElderly cannotStand false beforePeople ordinaryPermission = false := by
  cases infirmOrElderly <;> cases cannotStand <;> cases beforePeople <;> cases ordinaryPermission <;> decide

end CanonLaw.BookIV.Canon930
