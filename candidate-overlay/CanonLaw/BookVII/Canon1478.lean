import Std

namespace CanonLaw.BookVII.Canon1478

/- Canon 1478: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: minor personal participation exception. -/
def minorPersonalSpiritualTrialGate (spiritualOrConnectedCase : Bool) (useOfReason : Bool) (completedYears : Nat) : Bool :=
  (spiritualOrConnectedCase && useOfReason && (decide (completedYears ≥ 14)))

/-- p1: Ordinary representation requirement. -/
def minorRepresentationRule (minorOrLacksReason : Bool) (spiritualException : Bool) : Bool :=
  (minorOrLacksReason && (!spiritualException))

/-- Sufficient local test: fixing spiritualException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem minorRepresentationRule_blocked (minorOrLacksReason : Bool) :
    minorRepresentationRule minorOrLacksReason true = false := by
  cases minorOrLacksReason <;> decide

/-- p2: Replace conflicted or inadequate representative. -/
def judgeAppointedGuardianDuty (minor : Bool) (rightsConflictOrInadequateProtection : Bool) : Bool :=
  (minor && rightsConflictOrInadequateProtection)

/-- Sufficient local test: fixing rightsConflictOrInadequateProtection = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judgeAppointedGuardianDuty_blocked (minor : Bool) :
    judgeAppointedGuardianDuty minor false = false := by
  cases minor <;> decide

/-- p4: Exceptional personal participation. -/
def diminishedCapacityPersonalTrialGate (deprivedAdministrationOrDiminishedCapacity : Bool) (answersOwnDelict : Bool) (judgeOrders : Bool) : Bool :=
  (deprivedAdministrationOrDiminishedCapacity && (answersOwnDelict || judgeOrders))

/-- Sufficient local test: fixing deprivedAdministrationOrDiminishedCapacity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diminishedCapacityPersonalTrialGate_blocked (answersOwnDelict : Bool) (judgeOrders : Bool) :
    diminishedCapacityPersonalTrialGate false answersOwnDelict judgeOrders = false := by
  cases answersOwnDelict <;> cases judgeOrders <;> decide

/-- Sufficient local test: fixing deprivedAdministrationOrDiminishedCapacity = true, judgeOrders = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diminishedCapacityPersonalTrialGate_sufficient (answersOwnDelict : Bool) :
    diminishedCapacityPersonalTrialGate true answersOwnDelict true = true := by
  cases answersOwnDelict <;> decide

/-- Judicial curator for rational minor under fourteen, no parental consent needed. -/
def youngerMinorCuratorRoute (spiritualOrConnectedCase : Bool) (useOfReason : Bool) (completedYears : Nat) : Bool :=
  (spiritualOrConnectedCase && useOfReason && (decide (completedYears < 14)))

/-- Both personal and judicial curator routes exclude parental consent condition. -/
def minorNoParentalConsentRule (minor : Bool) (spiritualOrConnectedCase : Bool) (useOfReason : Bool) : Bool :=
  (minor && spiritualOrConnectedCase && useOfReason)

/-- Sufficient local test: fixing useOfReason = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem minorNoParentalConsentRule_blocked (minor : Bool) (spiritualOrConnectedCase : Bool) :
    minorNoParentalConsentRule minor spiritualOrConnectedCase false = false := by
  cases minor <;> cases spiritualOrConnectedCase <;> decide

end CanonLaw.BookVII.Canon1478
