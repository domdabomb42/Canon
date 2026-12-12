import Std

namespace CanonLaw.BookV.Canon1257

/- Canon 1257: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ecclesiastical goods classification. -/
def ecclesiasticalGoodsClassification (universalChurchOrHolySee : Bool) (publicJuridicPerson : Bool) : Bool :=
  (universalChurchOrHolySee || publicJuridicPerson)

/-- Sufficient local test: fixing publicJuridicPerson = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecclesiasticalGoodsClassification_sufficient (universalChurchOrHolySee : Bool) :
    ecclesiasticalGoodsClassification universalChurchOrHolySee true = true := by
  cases universalChurchOrHolySee <;> decide

/-- §2: private goods generally governed by statutes rather than these canons. -/
def privateGoodsDefaultStatuteScope (privateJuridicPerson : Bool) (ownsGoods : Bool) (expressOtherProvision : Bool) : Bool :=
  (privateJuridicPerson && ownsGoods && (!expressOtherProvision))

/-- Sufficient local test: fixing expressOtherProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateGoodsDefaultStatuteScope_blocked (privateJuridicPerson : Bool) (ownsGoods : Bool) :
    privateGoodsDefaultStatuteScope privateJuridicPerson ownsGoods true = false := by
  cases privateJuridicPerson <;> cases ownsGoods <;> decide

/-- §1: governed by Book V rules and own statutes; special applicability external. -/
def publicGoodsGovernanceScope (ecclesiasticalGoods : Bool) : Bool :=
  ecclesiasticalGoods

end CanonLaw.BookV.Canon1257
