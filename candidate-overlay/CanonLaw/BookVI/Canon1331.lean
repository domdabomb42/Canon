import Std

namespace CanonLaw.BookVI.Canon1331

/- Canon 1331: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2 item 2: governance act invalid; statutory exceptions separate. -/
def governanceInvalidity (excommunicationImposedOrDeclared : Bool) (actOfGovernance : Bool) : Bool :=
  (excommunicationImposedOrDeclared && actOfGovernance)

/-- Sufficient local test: fixing actOfGovernance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem governanceInvalidity_blocked (excommunicationImposedOrDeclared : Bool) :
    governanceInvalidity excommunicationImposedOrDeclared false = false := by
  cases excommunicationImposedOrDeclared <;> decide

/-- Prohibition subject to statutory suspension exceptions. -/
def eucharistOtherSacramentCelebrationBar (excommunicated : Bool) (celebratesSacrament : Bool) : Bool :=
  (excommunicated && celebratesSacrament)

/-- Sufficient local test: fixing celebratesSacrament = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem eucharistOtherSacramentCelebrationBar_blocked (excommunicated : Bool) :
    eucharistOtherSacramentCelebrationBar excommunicated false = false := by
  cases excommunicated <;> decide

/-- Reception restriction; c.1352 death exception. -/
def sacramentReceptionBar (excommunicated : Bool) (receivesSacrament : Bool) : Bool :=
  (excommunicated && receivesSacrament)

/-- Sufficient local test: fixing receivesSacrament = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacramentReceptionBar_blocked (excommunicated : Bool) :
    sacramentReceptionBar excommunicated false = false := by
  cases excommunicated <;> decide

/-- Liturgical prohibition. -/
def sacramentalOtherWorshipBar (excommunicated : Bool) (administersSacramentalOrOtherLiturgicalCeremony : Bool) : Bool :=
  (excommunicated && administersSacramentalOrOtherLiturgicalCeremony)

/-- Sufficient local test: fixing administersSacramentalOrOtherLiturgicalCeremony = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacramentalOtherWorshipBar_blocked (excommunicated : Bool) :
    sacramentalOtherWorshipBar excommunicated false = false := by
  cases excommunicated <;> decide

/-- Active participation, not mere presence. -/
def activeLiturgicalParticipationBar (excommunicated : Bool) (activeParticipationListedCelebration : Bool) : Bool :=
  (excommunicated && activeParticipationListedCelebration)

/-- Sufficient local test: fixing activeParticipationListedCelebration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem activeLiturgicalParticipationBar_blocked (excommunicated : Bool) :
    activeLiturgicalParticipationBar excommunicated false = false := by
  cases excommunicated <;> decide

/-- Office exercise prohibition not automatic loss. -/
def ecclesiasticalFunctionExerciseBar (excommunicated : Bool) (exercisesEcclesiasticalFunction : Bool) : Bool :=
  (excommunicated && exercisesEcclesiasticalFunction)

/-- Sufficient local test: fixing exercisesEcclesiasticalFunction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecclesiasticalFunctionExerciseBar_blocked (excommunicated : Bool) :
    ecclesiasticalFunctionExerciseBar excommunicated false = false := by
  cases excommunicated <;> decide

/-- Illiceity distinct from invalidity under §2. -/
def governanceExerciseBar (excommunicated : Bool) (governanceAct : Bool) : Bool :=
  (excommunicated && governanceAct)

/-- Sufficient local test: fixing governanceAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem governanceExerciseBar_blocked (excommunicated : Bool) :
    governanceExerciseBar excommunicated false = false := by
  cases excommunicated <;> decide

/-- Remove offender or suspend action; grave-reason exception. -/
def removeOrSuspendLiturgicalActionDuty (imposedOrDeclared : Bool) (prohibitedLiturgicalAction : Bool) (noGraveReasonOtherwise : Bool) : Bool :=
  (imposedOrDeclared && prohibitedLiturgicalAction && noGraveReasonOtherwise)

/-- Sufficient local test: fixing noGraveReasonOtherwise = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem removeOrSuspendLiturgicalActionDuty_blocked (imposedOrDeclared : Bool) (prohibitedLiturgicalAction : Bool) :
    removeOrSuspendLiturgicalActionDuty imposedOrDeclared prohibitedLiturgicalAction false = false := by
  cases imposedOrDeclared <;> cases prohibitedLiturgicalAction <;> decide

/-- Prohibition on benefiting, not revocation of title. -/
def benefitFromExistingPrivilegeBar (imposedOrDeclared : Bool) (benefitsFromExistingPrivilege : Bool) : Bool :=
  (imposedOrDeclared && benefitsFromExistingPrivilege)

/-- Sufficient local test: fixing benefitsFromExistingPrivilege = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem benefitFromExistingPrivilegeBar_blocked (imposedOrDeclared : Bool) :
    benefitFromExistingPrivilegeBar imposedOrDeclared false = false := by
  cases imposedOrDeclared <;> decide

/-- No acquisition of remuneration under merely ecclesiastical title. -/
def ecclesiasticalRemunerationNotAcquired (imposedOrDeclared : Bool) (merelyEcclesiasticalRemuneration : Bool) : Bool :=
  (imposedOrDeclared && merelyEcclesiasticalRemuneration)

/-- Sufficient local test: fixing merelyEcclesiasticalRemuneration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecclesiasticalRemunerationNotAcquired_blocked (imposedOrDeclared : Bool) :
    ecclesiasticalRemunerationNotAcquired imposedOrDeclared false = false := by
  cases imposedOrDeclared <;> decide

/-- Incapacity to acquire listed offices, rights, privileges and titles. -/
def acquisitionIncapacity (imposedOrDeclared : Bool) (acquisitionOfListedRightOrFunction : Bool) : Bool :=
  (imposedOrDeclared && acquisitionOfListedRightOrFunction)

/-- Sufficient local test: fixing acquisitionOfListedRightOrFunction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem acquisitionIncapacity_blocked (imposedOrDeclared : Bool) :
    acquisitionIncapacity imposedOrDeclared false = false := by
  cases imposedOrDeclared <;> decide

end CanonLaw.BookVI.Canon1331
