import Std

namespace CanonLaw.BookII.Canon490

/- Canon 490: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: exceptional opening of secret archive. -/
def vacantSeeSecretAccessGate (seeVacant : Bool) (diocesanAdministrator : Bool) (trueNecessity : Bool) : Bool :=
  (seeVacant && diocesanAdministrator && trueNecessity)

/-- Sufficient local test: fixing trueNecessity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacantSeeSecretAccessGate_blocked (seeVacant : Bool) (diocesanAdministrator : Bool) :
    vacantSeeSecretAccessGate seeVacant diocesanAdministrator false = false := by
  cases seeVacant <;> cases diocesanAdministrator <;> decide

/-- [p1] Key reserved to bishop. -/
def secretArchiveKeyReserved (bishop : Bool) : Bool :=
  bishop

/-- [p3] No removal from secret archive. -/
def secretArchiveRemovalBar (secretArchiveDocument : Bool) (removal : Bool) : Bool :=
  (secretArchiveDocument && removal)

/-- Sufficient local test: fixing removal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secretArchiveRemovalBar_blocked (secretArchiveDocument : Bool) :
    secretArchiveRemovalBar secretArchiveDocument false = false := by
  cases secretArchiveDocument <;> decide

/-- [p2] Exceptional access during vacancy by administrator himself. -/
def vacantSecretArchiveAccess (seeVacant : Bool) (realNecessity : Bool) (diocesanAdministrator : Bool) : Bool :=
  (seeVacant && realNecessity && diocesanAdministrator)

/-- Sufficient local test: fixing diocesanAdministrator = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacantSecretArchiveAccess_blocked (seeVacant : Bool) (realNecessity : Bool) :
    vacantSecretArchiveAccess seeVacant realNecessity false = false := by
  cases seeVacant <;> cases realNecessity <;> decide

end CanonLaw.BookII.Canon490
