import Std

namespace CanonLaw.BookV.Canon1265

/- Canon 1265: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary gate for private solicitors, mendicants exception separate. -/
def privateAlmsPermissionGate (ownOrdinaryWrittenPermission : Bool) (localOrdinaryWrittenPermission : Bool) : Bool :=
  (ownOrdinaryWrittenPermission && localOrdinaryWrittenPermission)

/-- Sufficient local test: fixing localOrdinaryWrittenPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateAlmsPermissionGate_blocked (ownOrdinaryWrittenPermission : Bool) :
    privateAlmsPermissionGate ownOrdinaryWrittenPermission false = false := by
  cases ownOrdinaryWrittenPermission <;> decide

/-- §1: protected mendicant right exception; both written permissions otherwise needed. -/
def privateAlmsProhibition (privatePerson : Bool) (piousOrEcclesialPurpose : Bool) (collectsAlms : Bool) (mendicantRight : Bool) (ownOrdinaryWrittenPermission : Bool) (localOrdinaryWrittenPermission : Bool) : Bool :=
  (privatePerson && piousOrEcclesialPurpose && collectsAlms && (!mendicantRight) && (!(ownOrdinaryWrittenPermission && localOrdinaryWrittenPermission)))

/-- Sufficient local test: fixing mendicantRight = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateAlmsProhibition_blocked (privatePerson : Bool) (piousOrEcclesialPurpose : Bool) (collectsAlms : Bool) (ownOrdinaryWrittenPermission : Bool) (localOrdinaryWrittenPermission : Bool) :
    privateAlmsProhibition privatePerson piousOrEcclesialPurpose collectsAlms true ownOrdinaryWrittenPermission localOrdinaryWrittenPermission = false := by
  cases privatePerson <;> cases piousOrEcclesialPurpose <;> cases collectsAlms <;> cases ownOrdinaryWrittenPermission <;> cases localOrdinaryWrittenPermission <;> decide

/-- §2: includes mendicants when within norm's scope. -/
def conferenceAlmsNormDuty (validConferenceNorm : Bool) (appliesToCollector : Bool) : Bool :=
  (validConferenceNorm && appliesToCollector)

/-- Sufficient local test: fixing appliesToCollector = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceAlmsNormDuty_blocked (validConferenceNorm : Bool) :
    conferenceAlmsNormDuty validConferenceNorm false = false := by
  cases validConferenceNorm <;> decide

end CanonLaw.BookV.Canon1265
