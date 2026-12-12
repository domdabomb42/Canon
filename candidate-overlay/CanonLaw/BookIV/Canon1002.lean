import Std

namespace CanonLaw.BookIV.Canon1002

/- Canon 1002: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Communal anointing requirements. -/
def communalAnointingGate (properPreparation : Bool) (disposition : Bool) (bishopNorms : Bool) : Bool :=
  (properPreparation && disposition && bishopNorms)

/-- Sufficient local test: fixing bishopNorms = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem communalAnointingGate_blocked (properPreparation : Bool) (disposition : Bool) :
    communalAnointingGate properPreparation disposition false = false := by
  cases properPreparation <;> cases disposition <;> decide

end CanonLaw.BookIV.Canon1002
