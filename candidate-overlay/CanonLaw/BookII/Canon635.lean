import Std

namespace CanonLaw.BookII.Canon635

/- Canon 635: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ecclesiastical goods rule. -/
def bookVApplies (religiousInstituteGoods : Bool) (expressOtherProvision : Bool) : Bool :=
  (religiousInstituteGoods && (!expressOtherProvision))

/-- Sufficient local test: fixing expressOtherProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bookVApplies_blocked (religiousInstituteGoods : Bool) :
    bookVApplies religiousInstituteGoods true = false := by
  cases religiousInstituteGoods <;> decide

/-- [p2] Proper norms express and protect poverty. -/
def institutePovertyGoodsNormDuty (religiousInstitute : Bool) : Bool :=
  religiousInstitute

end CanonLaw.BookII.Canon635
