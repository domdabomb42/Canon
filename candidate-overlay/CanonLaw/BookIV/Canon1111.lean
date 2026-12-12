import Std

namespace CanonLaw.BookIV.Canon1111

/- Canon 1111: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: general delegation conditions, priest/deacon restrictions separately. -/
def generalDelegationFormGate (validOffice : Bool) (withinTerritory : Bool) (expressSpecificPerson : Bool) (inWriting : Bool) : Bool :=
  (validOffice && withinTerritory && expressSpecificPerson && inWriting)

/-- Sufficient local test: fixing inWriting = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalDelegationFormGate_blocked (validOffice : Bool) (withinTerritory : Bool) (expressSpecificPerson : Bool) :
    generalDelegationFormGate validOffice withinTerritory expressSpecificPerson false = false := by
  cases validOffice <;> cases withinTerritory <;> cases expressSpecificPerson <;> decide

/-- p1: 2016 amendment reserves priest assistance in 1108p3 cases. -/
def easternMarriageDelegationLimit (delegatesMarriageAssistance : Bool) (easternMarriageRequiresPriest : Bool) (delegateNotPriest : Bool) : Bool :=
  (delegatesMarriageAssistance && easternMarriageRequiresPriest && delegateNotPriest)

/-- Sufficient local test: fixing delegateNotPriest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem easternMarriageDelegationLimit_blocked (delegatesMarriageAssistance : Bool) (easternMarriageRequiresPriest : Bool) :
    easternMarriageDelegationLimit delegatesMarriageAssistance easternMarriageRequiresPriest false = false := by
  cases delegatesMarriageAssistance <;> cases easternMarriageRequiresPriest <;> decide

/-- p2: Specific delegation validity distinct from general writing rule. -/
def specialDelegationSpecificMarriageGate (expressDelegation : Bool) (specificPerson : Bool) (specificMarriage : Bool) : Bool :=
  (expressDelegation && specificPerson && specificMarriage)

/-- Sufficient local test: fixing specificMarriage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialDelegationSpecificMarriageGate_blocked (expressDelegation : Bool) (specificPerson : Bool) :
    specialDelegationSpecificMarriageGate expressDelegation specificPerson false = false := by
  cases expressDelegation <;> cases specificPerson <;> decide

end CanonLaw.BookIV.Canon1111
