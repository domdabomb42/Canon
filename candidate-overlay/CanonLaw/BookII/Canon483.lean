import Std

namespace CanonLaw.BookII.Canon483

/- Canon 483: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: notary must be a priest. -/
def priestNotaryRequired (notarialCase : Bool) (priestReputationAtRisk : Bool) : Bool :=
  (notarialCase && priestReputationAtRisk)

/-- Sufficient local test: fixing priestReputationAtRisk = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priestNotaryRequired_blocked (notarialCase : Bool) :
    priestNotaryRequired notarialCase false = false := by
  cases notarialCase <;> decide

/-- [p1] Scope of authentication may be limited. -/
def additionalNotaryAppointmentGate (competentCurialAuthority : Bool) (specifiedNotarialScope : Bool) : Bool :=
  (competentCurialAuthority && specifiedNotarialScope)

/-- Sufficient local test: fixing specifiedNotarialScope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalNotaryAppointmentGate_blocked (competentCurialAuthority : Bool) :
    additionalNotaryAppointmentGate competentCurialAuthority false = false := by
  cases competentCurialAuthority <;> decide

/-- [p1] Public faith of writing or signature within appointment scope. -/
def otherNotaryPublicFaith (appointedNotary : Bool) (actWithinAssignedScope : Bool) : Bool :=
  (appointedNotary && actWithinAssignedScope)

/-- Sufficient local test: fixing actWithinAssignedScope = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherNotaryPublicFaith_blocked (appointedNotary : Bool) :
    otherNotaryPublicFaith appointedNotary false = false := by
  cases appointedNotary <;> decide

/-- [p2] Qualification for chancellor and notaries; priesthood required for priest reputation cases. -/
def notaryReputationQualification (notaryOrChancellor : Bool) (goodReputation : Bool) (aboveSuspicion : Bool) : Bool :=
  (notaryOrChancellor && goodReputation && aboveSuspicion)

/-- Sufficient local test: fixing aboveSuspicion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem notaryReputationQualification_blocked (notaryOrChancellor : Bool) (goodReputation : Bool) :
    notaryReputationQualification notaryOrChancellor goodReputation false = false := by
  cases notaryOrChancellor <;> cases goodReputation <;> decide

end CanonLaw.BookII.Canon483
