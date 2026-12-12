import Std

namespace CanonLaw.BookVII.Canon1527

/- Canon 1527: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: useful and licit proofs allowed. -/
def evidenceAdmissibilityGate (useful : Bool) (licit : Bool) : Bool :=
  (useful && licit)

/-- Sufficient local test: fixing licit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem evidenceAdmissibilityGate_blocked (useful : Bool) :
    evidenceAdmissibilityGate useful false = false := by
  cases useful <;> decide

/-- p2: Prompt judicial decision. -/
def rejectedProofReconsiderationDuty (proofRejected : Bool) (partyInsists : Bool) : Bool :=
  (proofRejected && partyInsists)

/-- Sufficient local test: fixing partyInsists = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rejectedProofReconsiderationDuty_blocked (proofRejected : Bool) :
    rejectedProofReconsiderationDuty proofRejected false = false := by
  cases proofRejected <;> decide

end CanonLaw.BookVII.Canon1527
