import Std

namespace CanonLaw.BookIV.Canon1142

/- Canon 1142: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Competence and conditions for dissolution favor. -/
def papalDissolutionGate (nonConsummated : Bool) (atLeastOneBaptized : Bool) (justCause : Bool) (atLeastOnePartyRequests : Bool) (romanPontiff : Bool) : Bool :=
  (nonConsummated && atLeastOneBaptized && justCause && atLeastOnePartyRequests && romanPontiff)

/-- Sufficient local test: fixing romanPontiff = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem papalDissolutionGate_blocked (nonConsummated : Bool) (atLeastOneBaptized : Bool) (justCause : Bool) (atLeastOnePartyRequests : Bool) :
    papalDissolutionGate nonConsummated atLeastOneBaptized justCause atLeastOnePartyRequests false = false := by
  cases nonConsummated <;> cases atLeastOneBaptized <;> cases justCause <;> cases atLeastOnePartyRequests <;> decide

end CanonLaw.BookIV.Canon1142
