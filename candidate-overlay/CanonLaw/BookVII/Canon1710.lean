import Std

namespace CanonLaw.BookVII.Canon1710

/- Canon 1710: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- General and ordinary procedural rules apply conditionally. -/
def ordinaryTrialRulesApply (caseReferredToTribunal : Bool) (natureAllows : Bool) (noSpecialRuleConflict : Bool) : Bool :=
  (caseReferredToTribunal && natureAllows && noSpecialRuleConflict)

/-- Sufficient local test: fixing noSpecialRuleConflict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryTrialRulesApply_blocked (caseReferredToTribunal : Bool) (natureAllows : Bool) :
    ordinaryTrialRulesApply caseReferredToTribunal natureAllows false = false := by
  cases caseReferredToTribunal <;> cases natureAllows <;> decide

end CanonLaw.BookVII.Canon1710
