import Std

namespace CanonLaw.BookV.Canon1281

/- Canon 1281: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: subject to statutes; invalidity distinct from civil effects. -/
def extraordinaryActInvalidity (exceedsOrdinaryLimits : Bool) (noPriorWrittenFaculty : Bool) : Bool :=
  (exceedsOrdinaryLimits && noPriorWrittenFaculty)

/-- Sufficient local test: fixing noPriorWrittenFaculty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraordinaryActInvalidity_blocked (exceedsOrdinaryLimits : Bool) :
    extraordinaryActInvalidity exceedsOrdinaryLimits false = false := by
  cases exceedsOrdinaryLimits <;> decide

/-- §2: residual competence to specify extraordinary acts. -/
def bishopExtraordinaryClassificationGate (statutesSilent : Bool) (personSubjectToBishop : Bool) (financeCouncilHeard : Bool) : Bool :=
  (statutesSilent && personSubjectToBishop && financeCouncilHeard)

/-- Sufficient local test: fixing financeCouncilHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopExtraordinaryClassificationGate_blocked (statutesSilent : Bool) (personSubjectToBishop : Bool) :
    bishopExtraordinaryClassificationGate statutesSilent personSubjectToBishop false = false := by
  cases statutesSilent <;> cases personSubjectToBishop <;> decide

/-- §3: responsibility only to extent of benefit, not blanket ratification. -/
def invalidActResponsibilityException (invalidAdministratorAct : Bool) (juridicPersonBenefited : Bool) : Bool :=
  (invalidAdministratorAct && juridicPersonBenefited)

/-- Sufficient local test: fixing juridicPersonBenefited = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem invalidActResponsibilityException_blocked (invalidAdministratorAct : Bool) :
    invalidActResponsibilityException invalidAdministratorAct false = false := by
  cases invalidAdministratorAct <;> decide

/-- §3: juridic person answers; action against damaging administrator remains. -/
def validIllegitimateActResponsibility (validAdministratorAct : Bool) (illegitimateAct : Bool) : Bool :=
  (validAdministratorAct && illegitimateAct)

/-- Sufficient local test: fixing illegitimateAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem validIllegitimateActResponsibility_blocked (validAdministratorAct : Bool) :
    validIllegitimateActResponsibility validAdministratorAct false = false := by
  cases validAdministratorAct <;> decide

/-- §3: preserve recourse against damaging administrator; actual remedy separate. -/
def recourseAgainstDamagingAdministrator (administratorCausedDamage : Bool) (validIllegitimateAct : Bool) : Bool :=
  (administratorCausedDamage && validIllegitimateAct)

/-- Sufficient local test: fixing validIllegitimateAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recourseAgainstDamagingAdministrator_blocked (administratorCausedDamage : Bool) :
    recourseAgainstDamagingAdministrator administratorCausedDamage false = false := by
  cases administratorCausedDamage <;> decide

end CanonLaw.BookV.Canon1281
