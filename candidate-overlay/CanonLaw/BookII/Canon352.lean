import Std

namespace CanonLaw.BookII.Canon352

/- Canon 352: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: dean selection fragment; special law review required. -/
def deanElectionGate (suburbicarianCardinal : Bool) (electedByQualifiedGroup : Bool) (popeApproves : Bool) : Bool :=
  (suburbicarianCardinal && electedByQualifiedGroup && popeApproves)

/-- Sufficient local test: fixing popeApproves = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deanElectionGate_blocked (suburbicarianCardinal : Bool) (electedByQualifiedGroup : Bool) :
    deanElectionGate suburbicarianCardinal electedByQualifiedGroup false = false := by
  cases suburbicarianCardinal <;> cases electedByQualifiedGroup <;> decide

/-- [p3] Same elector/candidate rules as dean, with dean presiding; exceptional law external. -/
def subdeanElectionGate (eligibleElectors : Bool) (eligibleCandidate : Bool) (elected : Bool) (deanPresides : Bool) (papalApproval : Bool) : Bool :=
  (eligibleElectors && eligibleCandidate && elected && deanPresides && papalApproval)

/-- Sufficient local test: fixing papalApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem subdeanElectionGate_blocked (eligibleElectors : Bool) (eligibleCandidate : Bool) (elected : Bool) (deanPresides : Bool) :
    subdeanElectionGate eligibleElectors eligibleCandidate elected deanPresides false = false := by
  cases eligibleElectors <;> cases eligibleCandidate <;> cases elected <;> cases deanPresides <;> decide

/-- [p4] Duty to acquire domicile. -/
def romeDomicileDuty (deanOrSubdean : Bool) (hasRomeDomicile : Bool) : Bool :=
  (deanOrSubdean && (!hasRomeDomicile))

/-- Sufficient local test: fixing hasRomeDomicile = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem romeDomicileDuty_blocked (deanOrSubdean : Bool) :
    romeDomicileDuty deanOrSubdean true = false := by
  cases deanOrSubdean <;> decide

/-- [p1] No governance power over other cardinals from dean status alone. -/
def collegeDeanNoGovernance (deanOrSubdean : Bool) (purportedPowerOverCardinals : Bool) : Bool :=
  (deanOrSubdean && purportedPowerOverCardinals)

/-- Sufficient local test: fixing purportedPowerOverCardinals = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem collegeDeanNoGovernance_blocked (deanOrSubdean : Bool) :
    collegeDeanNoGovernance deanOrSubdean false = false := by
  cases deanOrSubdean <;> decide

end CanonLaw.BookII.Canon352
