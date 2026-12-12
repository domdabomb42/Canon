import Std

namespace CanonLaw.BookI.Canon135

/- Canon 135: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: lower contrary legislation invalid. -/
def lowerContraryInvalid (lowerLegislator : Bool) (contraryHigherLaw : Bool) : Bool :=
  (lowerLegislator && contraryHigherLaw)

/-- Sufficient local test: fixing contraryHigherLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lowerContraryInvalid_blocked (lowerLegislator : Bool) :
    lowerContraryInvalid lowerLegislator false = false := by
  cases lowerLegislator <;> decide

/-- §2: lower legislative delegation requires explicit legal provision. -/
def lowerDelegationGate (belowSupreme : Bool) (explicitPermission : Bool) : Bool :=
  ((!belowSupreme) || explicitPermission)

/-- Sufficient local test: fixing explicitPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lowerDelegationGate_sufficient (belowSupreme : Bool) :
    lowerDelegationGate belowSupreme true = true := by
  cases belowSupreme <;> decide

/-- §1: three powers, can coexist in holder; category of particular act supplied. -/
def governanceKinds (governance : Bool) (legislativeExecutiveOrJudicial : Bool) : Bool :=
  (governance && legislativeExecutiveOrJudicial)

/-- Sufficient local test: fixing legislativeExecutiveOrJudicial = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem governanceKinds_blocked (governance : Bool) :
    governanceKinds governance false = false := by
  cases governance <;> decide

/-- §2: exercise in law-prescribed manner. -/
def legislativeModeDuty (legislativeExercise : Bool) : Bool :=
  legislativeExercise

/-- §3: judges/colleges act in prescribed manner. -/
def judicialModeDuty (judicialExercise : Bool) : Bool :=
  judicialExercise

/-- §3: cannot delegate judicial power except preparatory acts for decree/sentence. -/
def judicialDelegationBar (judicialPower : Bool) (preparatoryAct : Bool) : Bool :=
  (judicialPower && (!preparatoryAct))

/-- Sufficient local test: fixing preparatoryAct = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialDelegationBar_blocked (judicialPower : Bool) :
    judicialDelegationBar judicialPower true = false := by
  cases judicialPower <;> decide

/-- §4: subsequent canons govern executive exercise. -/
def executiveRegime (executiveExercise : Bool) : Bool :=
  executiveExercise

end CanonLaw.BookI.Canon135
