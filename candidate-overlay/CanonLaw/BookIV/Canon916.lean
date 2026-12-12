import Std

namespace CanonLaw.BookIV.Canon916

/- Canon 916: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exception for person conscious of grave sin, with associated duties. -/
def consciousSinException (graveReason : Bool) (noOpportunityForConfession : Bool) (perfectContrition : Bool) (resolveConfessSoon : Bool) : Bool :=
  (graveReason && noOpportunityForConfession && perfectContrition && resolveConfessSoon)

/-- Sufficient local test: fixing resolveConfessSoon = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consciousSinException_blocked (graveReason : Bool) (noOpportunityForConfession : Bool) (perfectContrition : Bool) :
    consciousSinException graveReason noOpportunityForConfession perfectContrition false = false := by
  cases graveReason <;> cases noOpportunityForConfession <;> cases perfectContrition <;> decide

end CanonLaw.BookIV.Canon916
