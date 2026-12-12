import Std

namespace CanonLaw.BookVII.Canon1737

/- Canon 1737: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: start determined by c1734–1735, not by this predicate. -/
def recourseTimeliness (usefulDays : Nat) : Bool :=
  (decide (usefulDays ≤ 15))

/-- §3: conditional discretionary route. -/
def discretionarySuspensionGate (graveCause : Bool) (safeguardsSalvationOfSouls : Bool) : Bool :=
  (graveCause && safeguardsSalvationOfSouls)

/-- Sufficient local test: fixing safeguardsSalvationOfSouls = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem discretionarySuspensionGate_blocked (graveCause : Bool) :
    discretionarySuspensionGate graveCause false = false := by
  cases graveCause <;> decide

/-- §1: right to hierarchical recourse subject to timeliness and scope. -/
def recourseRightGate (claimsAggrievement : Bool) (justReason : Bool) : Bool :=
  (claimsAggrievement && justReason)

/-- Sufficient local test: fixing justReason = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recourseRightGate_blocked (claimsAggrievement : Bool) :
    recourseRightGate claimsAggrievement false = false := by
  cases claimsAggrievement <;> decide

/-- §1: immediate transmission to competent superior. -/
def authorTransmissionDuty (recourseFiledWithAuthor : Bool) : Bool :=
  recourseFiledWithAuthor

end CanonLaw.BookVII.Canon1737
