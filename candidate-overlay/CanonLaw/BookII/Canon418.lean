import Std

namespace CanonLaw.BookII.Canon418

/- Canon 418: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: not vacancy merely upon notice. -/
def oldSeeVacantByTransfer (transferNotified : Bool) (newDiocesePossessed : Bool) : Bool :=
  (transferNotified && newDiocesePossessed)

/-- Sufficient local test: fixing newDiocesePossessed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oldSeeVacantByTransfer_blocked (transferNotified : Bool) :
    oldSeeVacantByTransfer transferNotified false = false := by
  cases transferNotified <;> decide

/-- [p2] Period after transfer notice until canonical possession of new diocese. -/
def transitionalBishopPeriod (certainTransferNotice : Bool) (newDiocesePossessed : Bool) : Bool :=
  (certainTransferNotice && (!newDiocesePossessed))

/-- Sufficient local test: fixing newDiocesePossessed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transitionalBishopPeriod_blocked (certainTransferNotice : Bool) :
    transitionalBishopPeriod certainTransferNotice true = false := by
  cases certainTransferNotice <;> decide

/-- [p2i1] Administrator powers and duties in former diocese. -/
def transferredBishopAdministratorPowers (certainTransferNotice : Bool) (newDiocesePossessed : Bool) : Bool :=
  (certainTransferNotice && (!newDiocesePossessed))

/-- Sufficient local test: fixing newDiocesePossessed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferredBishopAdministratorPowers_blocked (certainTransferNotice : Bool) :
    transferredBishopAdministratorPowers certainTransferNotice true = false := by
  cases certainTransferNotice <;> decide

/-- [p2i1] Vicar powers cease subject to c.409 §2. -/
def formerVicarPowerCeases (certainTransferNotice : Bool) (newDiocesePossessed : Bool) (exception409 : Bool) : Bool :=
  (certainTransferNotice && (!newDiocesePossessed) && (!exception409))

/-- Sufficient local test: fixing exception409 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem formerVicarPowerCeases_blocked (certainTransferNotice : Bool) (newDiocesePossessed : Bool) :
    formerVicarPowerCeases certainTransferNotice newDiocesePossessed true = false := by
  cases certainTransferNotice <;> cases newDiocesePossessed <;> decide

/-- [p2i2] Full office remuneration during transition. -/
def transferredBishopFullRemuneration (certainTransferNotice : Bool) (newDiocesePossessed : Bool) : Bool :=
  (certainTransferNotice && (!newDiocesePossessed))

/-- Sufficient local test: fixing newDiocesePossessed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferredBishopFullRemuneration_blocked (certainTransferNotice : Bool) :
    transferredBishopFullRemuneration certainTransferNotice true = false := by
  cases certainTransferNotice <;> decide

end CanonLaw.BookII.Canon418
