import Std

namespace CanonLaw.BookVII.Canon1425

/- Canon 1425: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: general first-instance exception, clerical judge and assessors separately. -/
def singleJudgeExceptionalGate (collegiateImpossible : Bool) (conferencePermission : Bool) : Bool :=
  (collegiateImpossible && conferencePermission)

/-- Sufficient local test: fixing conferencePermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem singleJudgeExceptionalGate_blocked (collegiateImpossible : Bool) :
    singleJudgeExceptionalGate collegiateImpossible false = false := by
  cases collegiateImpossible <;> decide

/-- p1i1: Three judge reservation subject to applicable exceptional route. -/
def ordinationBondCollegiateReservation (contentious : Bool) (ordinationBond : Bool) : Bool :=
  (contentious && ordinationBond)

/-- Sufficient local test: fixing ordinationBond = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationBondCollegiateReservation_blocked (contentious : Bool) :
    ordinationBondCollegiateReservation contentious false = false := by
  cases contentious <;> decide

/-- p1i1: Three judge reservation subject to special procedural norms. -/
def marriageBondCollegiateReservation (contentious : Bool) (marriageBond : Bool) (specialMarriageProcessException : Bool) : Bool :=
  (contentious && marriageBond && (!specialMarriageProcessException))

/-- Sufficient local test: fixing specialMarriageProcessException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageBondCollegiateReservation_blocked (contentious : Bool) (marriageBond : Bool) :
    marriageBondCollegiateReservation contentious marriageBond true = false := by
  cases contentious <;> cases marriageBond <;> decide

/-- p1i2: Three judge reservation. -/
def dismissalClericalStateCollegiateReservation (penal : Bool) (possibleDismissalClericalState : Bool) : Bool :=
  (penal && possibleDismissalClericalState)

/-- Sufficient local test: fixing possibleDismissalClericalState = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalClericalStateCollegiateReservation_blocked (penal : Bool) :
    dismissalClericalStateCollegiateReservation penal false = false := by
  cases penal <;> decide

/-- p1i2: Three judge reservation. -/
def excommunicationCollegiateReservation (penal : Bool) (imposeOrDeclareExcommunication : Bool) : Bool :=
  (penal && imposeOrDeclareExcommunication)

/-- Sufficient local test: fixing imposeOrDeclareExcommunication = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem excommunicationCollegiateReservation_blocked (penal : Bool) :
    excommunicationCollegiateReservation penal false = false := by
  cases penal <;> decide

/-- p2: Three or five judges at bishop's discretion. -/
def largerCollegeAssignmentGate (bishop : Bool) (difficultOrImportantCase : Bool) (judges : Nat) : Bool :=
  (bishop && difficultOrImportantCase && ((decide (judges = 3)) || (decide (judges = 5))))

/-- p3: Assign judges by rotation. -/
def turnAssignmentDuty (judicialVicar : Bool) (bishopSpecialProvision : Bool) : Bool :=
  (judicialVicar && (!bishopSpecialProvision))

/-- Sufficient local test: fixing bishopSpecialProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem turnAssignmentDuty_blocked (judicialVicar : Bool) :
    turnAssignmentDuty judicialVicar true = false := by
  cases judicialVicar <;> decide

/-- p5: No substitution without stringent cause in decree. -/
def assignedJudgeSubstitutionGate (judicialVicar : Bool) (mostGraveCause : Bool) (expressedInDecree : Bool) : Bool :=
  (judicialVicar && mostGraveCause && expressedInDecree)

/-- Sufficient local test: fixing expressedInDecree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem assignedJudgeSubstitutionGate_blocked (judicialVicar : Bool) (mostGraveCause : Bool) :
    assignedJudgeSubstitutionGate judicialVicar mostGraveCause false = false := by
  cases judicialVicar <;> cases mostGraveCause <;> decide

/-- Permission only while impossibility lasts. -/
def continuingSingleClericalJudgePermission (firstInstance : Bool) (collegeImpossible : Bool) (conferencePermission : Bool) (bishopEntrusts : Bool) (clericalJudge : Bool) : Bool :=
  (firstInstance && collegeImpossible && conferencePermission && bishopEntrusts && clericalJudge)

/-- Sufficient local test: fixing clericalJudge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem continuingSingleClericalJudgePermission_blocked (firstInstance : Bool) (collegeImpossible : Bool) (conferencePermission : Bool) (bishopEntrusts : Bool) :
    continuingSingleClericalJudgePermission firstInstance collegeImpossible conferencePermission bishopEntrusts false = false := by
  cases firstInstance <;> cases collegeImpossible <;> cases conferencePermission <;> cases bishopEntrusts <;> decide

/-- Use assessor and auditor where possible. -/
def assessorAuditorProvisionDuty (exceptionalSingleJudge : Bool) (feasible : Bool) : Bool :=
  (exceptionalSingleJudge && feasible)

/-- Sufficient local test: fixing feasible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem assessorAuditorProvisionDuty_blocked (exceptionalSingleJudge : Bool) :
    assessorAuditorProvisionDuty exceptionalSingleJudge false = false := by
  cases exceptionalSingleJudge <;> decide

end CanonLaw.BookVII.Canon1425
