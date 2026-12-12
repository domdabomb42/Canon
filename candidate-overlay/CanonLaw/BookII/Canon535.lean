import Std

namespace CanonLaw.BookII.Canon535

/- Canon 535: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: formalities, not inferred validity condition. -/
def parishDocumentFormalities (canonicalStatusOrJuridicDocument : Bool) (pastorOrDelegateSigned : Bool) (parishSeal : Bool) : Bool :=
  (canonicalStatusOrJuridicDocument && pastorOrDelegateSigned && parishSeal)

/-- Sufficient local test: fixing parishSeal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishDocumentFormalities_blocked (canonicalStatusOrJuridicDocument : Bool) (pastorOrDelegateSigned : Bool) :
    parishDocumentFormalities canonicalStatusOrJuridicDocument pastorOrDelegateSigned false = false := by
  cases canonicalStatusOrJuridicDocument <;> cases pastorOrDelegateSigned <;> decide

/-- [p1] Baptism, marriage, death and other mandated records; accurate preservation. -/
def parishRegisterDuty (parish : Bool) : Bool :=
  parish

/-- [p2] 2016 amendment: record sui iuris enrollment or transfer, and reflect on certificate. -/
def baptismRecordEnrollmentTransferDuty (baptismRegister : Bool) (enrollmentOrTransferOccurred : Bool) : Bool :=
  (baptismRegister && enrollmentOrTransferOccurred)

/-- Sufficient local test: fixing enrollmentOrTransferOccurred = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismRecordEnrollmentTransferDuty_blocked (baptismRegister : Bool) :
    baptismRecordEnrollmentTransferDuty baptismRegister false = false := by
  cases baptismRegister <;> decide

/-- [p2] Confirmation, marriage subject to c.1133, adoption, orders, perpetual profession; reflect on certificate. -/
def baptismRecordOtherStatusDuty (baptismRegister : Bool) (recordableCanonicalStatusEvent : Bool) : Bool :=
  (baptismRegister && recordableCanonicalStatusEvent)

/-- Sufficient local test: fixing recordableCanonicalStatusEvent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismRecordOtherStatusDuty_blocked (baptismRegister : Bool) :
    baptismRecordOtherStatusDuty baptismRegister false = false := by
  cases baptismRegister <;> decide

/-- [p4] Protect registers and bishop letters; inspection and exclusion of outsiders. -/
def parishArchiveDuty (parish : Bool) : Bool :=
  parish

/-- [p5] Particular law governs preservation. -/
def oldRegisterPreservationDuty (parish : Bool) (olderRegisters : Bool) : Bool :=
  (parish && olderRegisters)

/-- Sufficient local test: fixing olderRegisters = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oldRegisterPreservationDuty_blocked (parish : Bool) :
    oldRegisterPreservationDuty parish false = false := by
  cases parish <;> decide

end CanonLaw.BookII.Canon535
