import Std

namespace CanonLaw.BookVI.Canon1333

/- Canon 1333: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: invalidity requires specified nullifying norm. -/
def suspensionGovernanceInvalidityGate (suspensionImposedOrDeclared : Bool) (lawOrPreceptPrescribesNullity : Bool) (actOfGovernanceWithinScope : Bool) : Bool :=
  (suspensionImposedOrDeclared && lawOrPreceptPrescribesNullity && actOfGovernanceWithinScope)

/-- Sufficient local test: fixing actOfGovernanceWithinScope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suspensionGovernanceInvalidityGate_blocked (suspensionImposedOrDeclared : Bool) (lawOrPreceptPrescribesNullity : Bool) :
    suspensionGovernanceInvalidityGate suspensionImposedOrDeclared lawOrPreceptPrescribesNullity false = false := by
  cases suspensionImposedOrDeclared <;> cases lawOrPreceptPrescribesNullity <;> decide

/-- Suspension may restrict order acts, without deprivation of order. -/
def orderExerciseSuspensionBar (suspended : Bool) (orderActWithinScope : Bool) : Bool :=
  (suspended && orderActWithinScope)

/-- Sufficient local test: fixing orderActWithinScope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem orderExerciseSuspensionBar_blocked (suspended : Bool) :
    orderExerciseSuspensionBar suspended false = false := by
  cases suspended <;> decide

/-- Prohibition distinct from nullity. -/
def governanceSuspensionBar (suspended : Bool) (governanceActWithinScope : Bool) : Bool :=
  (suspended && governanceActWithinScope)

/-- Sufficient local test: fixing governanceActWithinScope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem governanceSuspensionBar_blocked (suspended : Bool) :
    governanceSuspensionBar suspended false = false := by
  cases suspended <;> decide

/-- Office function restriction within defined scope. -/
def officeFunctionSuspensionBar (suspended : Bool) (officeFunctionWithinScope : Bool) : Bool :=
  (suspended && officeFunctionWithinScope)

/-- Sufficient local test: fixing officeFunctionWithinScope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeFunctionSuspensionBar_blocked (suspended : Bool) :
    officeFunctionSuspensionBar suspended false = false := by
  cases suspended <;> decide

/-- Suspension cannot affect office or governance outside superior control. -/
def outsideSuperiorControlExclusion (officeOrGovernance : Bool) (outsideSuperiorControl : Bool) : Bool :=
  (officeOrGovernance && outsideSuperiorControl)

/-- Sufficient local test: fixing outsideSuperiorControl = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem outsideSuperiorControlExclusion_blocked (officeOrGovernance : Bool) :
    outsideSuperiorControlExclusion officeOrGovernance false = false := by
  cases officeOrGovernance <;> decide

/-- Office-derived residence right not affected by suspension. -/
def residenceRightExclusion (residenceRightByOffice : Bool) : Bool :=
  residenceRightByOffice

/-- Automatic suspension does not affect office goods administration right. -/
def automaticSuspensionGoodsExclusion (automaticSuspension : Bool) (officeGoodsAdministrationRight : Bool) : Bool :=
  (automaticSuspension && officeGoodsAdministrationRight)

/-- Sufficient local test: fixing officeGoodsAdministrationRight = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem automaticSuspensionGoodsExclusion_blocked (automaticSuspension : Bool) :
    automaticSuspensionGoodsExclusion automaticSuspension false = false := by
  cases automaticSuspension <;> decide

/-- Restitution even if receipt in good faith. -/
def unlawfulBenefitRestitutionDuty (suspensionBarsBenefits : Bool) (benefitUnlawfullyReceived : Bool) : Bool :=
  (suspensionBarsBenefits && benefitUnlawfullyReceived)

/-- Sufficient local test: fixing benefitUnlawfullyReceived = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unlawfulBenefitRestitutionDuty_blocked (suspensionBarsBenefits : Bool) :
    unlawfulBenefitRestitutionDuty suspensionBarsBenefits false = false := by
  cases suspensionBarsBenefits <;> decide

end CanonLaw.BookVI.Canon1333
