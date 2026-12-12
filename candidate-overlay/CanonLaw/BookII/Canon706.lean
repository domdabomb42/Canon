import Std

namespace CanonLaw.BookII.Canon706

/- Canon 706: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 3: donor intention controls disposition. -/
def donorIntentDuty (religiousBishop : Bool) (goodsNotAcquiredPersonally : Bool) : Bool :=
  (religiousBishop && goodsNotAcquiredPersonally)

/-- Sufficient local test: fixing goodsNotAcquiredPersonally = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem donorIntentDuty_blocked (religiousBishop : Bool) :
    donorIntentDuty religiousBishop false = false := by
  cases religiousBishop <;> decide

/-- [maini1] Use, usufruct and administration of newly received goods; title belongs to specified entity. -/
def religiousBishopAfterRenunciationUse (religiousBishop : Bool) (lostOwnershipByProfession : Bool) : Bool :=
  (religiousBishop && lostOwnershipByProfession)

/-- Sufficient local test: fixing lostOwnershipByProfession = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousBishopAfterRenunciationUse_blocked (religiousBishop : Bool) :
    religiousBishopAfterRenunciationUse religiousBishop false = false := by
  cases religiousBishop <;> decide

/-- [maini1] Property acquired for particular church under specified route. -/
def religiousBishopParticularChurchOwnership (religiousBishop : Bool) (lostOwnershipByProfession : Bool) (diocesanOrEquivalent : Bool) : Bool :=
  (religiousBishop && lostOwnershipByProfession && diocesanOrEquivalent)

/-- Sufficient local test: fixing diocesanOrEquivalent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousBishopParticularChurchOwnership_blocked (religiousBishop : Bool) (lostOwnershipByProfession : Bool) :
    religiousBishopParticularChurchOwnership religiousBishop lostOwnershipByProfession false = false := by
  cases religiousBishop <;> cases lostOwnershipByProfession <;> decide

/-- [maini2] Recovers use, usufruct and administration of former goods; later acquisitions his own. -/
def religiousBishopRetainedOwnershipRecovery (religiousBishop : Bool) (retainedOwnershipByProfession : Bool) : Bool :=
  (religiousBishop && retainedOwnershipByProfession)

/-- Sufficient local test: fixing retainedOwnershipByProfession = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousBishopRetainedOwnershipRecovery_blocked (religiousBishop : Bool) :
    religiousBishopRetainedOwnershipRecovery religiousBishop false = false := by
  cases religiousBishop <;> decide

end CanonLaw.BookII.Canon706
