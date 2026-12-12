import Std

namespace CanonLaw.BookII.Canon278

/- Canon 278: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: restriction on forming or joining incompatible associations. -/
def associationRestriction (cleric : Bool) (incompatiblePurposeOrActivity : Bool) (preventsDiligentFunction : Bool) : Bool :=
  (cleric && (incompatiblePurposeOrActivity || preventsDiligentFunction))

/-- Sufficient local test: fixing cleric = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationRestriction_blocked (incompatiblePurposeOrActivity : Bool) (preventsDiligentFunction : Bool) :
    associationRestriction false incompatiblePurposeOrActivity preventsDiligentFunction = false := by
  cases incompatiblePurposeOrActivity <;> cases preventsDiligentFunction <;> decide

/-- Sufficient local test: fixing cleric = true, preventsDiligentFunction = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationRestriction_sufficient (incompatiblePurposeOrActivity : Bool) :
    associationRestriction true incompatiblePurposeOrActivity true = true := by
  cases incompatiblePurposeOrActivity <;> decide

/-- [p1] Not unrestricted association right. -/
def secularClericAssociationRight (secularCleric : Bool) (purposeCompatible : Bool) : Bool :=
  (secularCleric && purposeCompatible)

/-- Sufficient local test: fixing purposeCompatible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularClericAssociationRight_blocked (secularCleric : Bool) :
    secularClericAssociationRight secularCleric false = false := by
  cases secularCleric <;> decide

/-- [p2] Specific favored associations. -/
def approvedClericAssociationsEsteemDuty (secularCleric : Bool) (recognizedStatutes : Bool) (approvedLifeRule : Bool) (promotesUnity : Bool) : Bool :=
  (secularCleric && recognizedStatutes && approvedLifeRule && promotesUnity)

/-- Sufficient local test: fixing promotesUnity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem approvedClericAssociationsEsteemDuty_blocked (secularCleric : Bool) (recognizedStatutes : Bool) (approvedLifeRule : Bool) :
    approvedClericAssociationsEsteemDuty secularCleric recognizedStatutes approvedLifeRule false = false := by
  cases secularCleric <;> cases recognizedStatutes <;> cases approvedLifeRule <;> decide

end CanonLaw.BookII.Canon278
