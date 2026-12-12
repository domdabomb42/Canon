import Std

namespace CanonLaw.BookVII.Canon1426

/- Canon 1426: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: majority of votes in collegiate tribunal, valid college assumed. -/
def majorityDecisionGate (votesFor : Nat) (totalVotes : Nat) : Bool :=
  ((decide (votesFor ≤ totalVotes)) && (decide ((votesFor * 2) > totalVotes)))

/-- p2: Vicar or adjunct presides where possible. -/
def judicialVicarPresidencyPreference (collegiateTribunal : Bool) (possibleVicarPresides : Bool) : Bool :=
  (collegiateTribunal && possibleVicarPresides)

/-- Sufficient local test: fixing possibleVicarPresides = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judicialVicarPresidencyPreference_blocked (collegiateTribunal : Bool) :
    judicialVicarPresidencyPreference collegiateTribunal false = false := by
  cases collegiateTribunal <;> decide

/-- Collegial proceedings, not merely majority voting. -/
def collegialConductDuty (collegiateTribunal : Bool) : Bool :=
  collegiateTribunal

end CanonLaw.BookVII.Canon1426
