import Std

namespace CanonLaw.BookII.Canon282

/- Canon 282: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: simplicity and avoidance of vanity; §2 use of surplus ecclesiastical-office goods. -/
def simplicityDuty (cleric : Bool) : Bool :=
  cleric

/-- [p2] Only surplus after support and state obligations; intention directed to Church and charity. -/
def surplusGoodsCharityOrientation (cleric : Bool) (surplusOfficeDerivedGoods : Bool) : Bool :=
  (cleric && surplusOfficeDerivedGoods)

/-- Sufficient local test: fixing surplusOfficeDerivedGoods = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem surplusGoodsCharityOrientation_blocked (cleric : Bool) :
    surplusGoodsCharityOrientation cleric false = false := by
  cases cleric <;> decide

end CanonLaw.BookII.Canon282
