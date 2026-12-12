import Std

namespace CanonLaw.BookII.Canon741

/- Canon 741: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: acquisition on behalf of society. -/
def goodsAcquiredBySociety (societyMember : Bool) (goodsAcquiredForSociety : Bool) : Bool :=
  (societyMember && goodsAcquiredForSociety)

/-- Sufficient local test: fixing goodsAcquiredForSociety = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem goodsAcquiredBySociety_blocked (societyMember : Bool) :
    goodsAcquiredBySociety societyMember false = false := by
  cases societyMember <;> decide

/-- [p1] Society is juridic person; parts/houses conditional; Book V and specified norms apply. -/
def societyPropertyCapacityGate (societyOrPartOrHouse : Bool) (constitutionalExclusion : Bool) : Bool :=
  (societyOrPartOrHouse && (!constitutionalExclusion))

/-- Sufficient local test: fixing constitutionalExclusion = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem societyPropertyCapacityGate_blocked (societyOrPartOrHouse : Bool) :
    societyPropertyCapacityGate societyOrPartOrHouse true = false := by
  cases societyOrPartOrHouse <;> decide

end CanonLaw.BookII.Canon741
