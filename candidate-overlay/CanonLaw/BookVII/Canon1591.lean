import Std

namespace CanonLaw.BookVII.Canon1591

/- Canon 1591: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- May revoke/reform decree or interlocutory sentence. -/
def interlocutoryReformGate (beforePrincipalCaseEnds : Bool) (justReason : Bool) (partiesHeard : Bool) : Bool :=
  (beforePrincipalCaseEnds && justReason && partiesHeard)

/-- Sufficient local test: fixing partiesHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interlocutoryReformGate_blocked (beforePrincipalCaseEnds : Bool) (justReason : Bool) :
    interlocutoryReformGate beforePrincipalCaseEnds justReason false = false := by
  cases beforePrincipalCaseEnds <;> cases justReason <;> decide

/-- Party request or ex officio; definitive force interactions separately assessed. -/
def interlocutoryReformScope (beforePrincipalCaseEnds : Bool) (decreeOrInterlocutory : Bool) (justReason : Bool) (partiesHeard : Bool) : Bool :=
  (beforePrincipalCaseEnds && decreeOrInterlocutory && justReason && partiesHeard)

/-- Sufficient local test: fixing partiesHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interlocutoryReformScope_blocked (beforePrincipalCaseEnds : Bool) (decreeOrInterlocutory : Bool) (justReason : Bool) :
    interlocutoryReformScope beforePrincipalCaseEnds decreeOrInterlocutory justReason false = false := by
  cases beforePrincipalCaseEnds <;> cases decreeOrInterlocutory <;> cases justReason <;> decide

end CanonLaw.BookVII.Canon1591
