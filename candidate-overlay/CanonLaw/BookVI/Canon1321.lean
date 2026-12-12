import Std

namespace CanonLaw.BookVI.Canon1321

/- Canon 1321: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: necessary conditions; innocence presumed and exceptions separate. -/
def punishmentNecessaryGate (externalViolation : Bool) (graveImputability : Bool) (culpableOrMalicious : Bool) : Bool :=
  (externalViolation && graveImputability && culpableOrMalicious)

/-- Sufficient local test: fixing culpableOrMalicious = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem punishmentNecessaryGate_blocked (externalViolation : Bool) (graveImputability : Bool) :
    punishmentNecessaryGate externalViolation graveImputability false = false := by
  cases externalViolation <;> cases graveImputability <;> decide

/-- §1: innocence until contrary proved; distinct from imputability presumption. -/
def innocencePresumption (contraryProved : Bool) : Bool :=
  (!contraryProved)

/-- §3: negligence exception to punishment. -/
def negligencePunishmentBar (violationFromLackOfDiligence : Bool) (expressPenaltyProvision : Bool) : Bool :=
  (violationFromLackOfDiligence && (!expressPenaltyProvision))

/-- Sufficient local test: fixing expressPenaltyProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem negligencePunishmentBar_blocked (violationFromLackOfDiligence : Bool) :
    negligencePunishmentBar violationFromLackOfDiligence true = false := by
  cases violationFromLackOfDiligence <;> decide

/-- §4: evidentiary presumption, not proof of guilt or sufficient penalty ground. -/
def imputabilityPresumption (externalViolation : Bool) (contraryAppears : Bool) : Bool :=
  (externalViolation && (!contraryAppears))

/-- Sufficient local test: fixing contraryAppears = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem imputabilityPresumption_blocked (externalViolation : Bool) :
    imputabilityPresumption externalViolation true = false := by
  cases externalViolation <;> decide

/-- Statutory penalty ground, still subject to other liability conditions. -/
def deliberateViolationStatutoryGround (deliberateViolation : Bool) (penaltyProvided : Bool) : Bool :=
  (deliberateViolation && penaltyProvided)

/-- Sufficient local test: fixing penaltyProvided = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deliberateViolationStatutoryGround_blocked (deliberateViolation : Bool) :
    deliberateViolationStatutoryGround deliberateViolation false = false := by
  cases deliberateViolation <;> decide

end CanonLaw.BookVI.Canon1321
