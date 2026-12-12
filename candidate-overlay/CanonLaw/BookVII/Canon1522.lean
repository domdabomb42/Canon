import Std

namespace CanonLaw.BookVII.Canon1522

/- Canon 1522: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Acts of case may retain force; procedural acts extinguished. -/
def meritsActsReuseGate (abatement : Bool) (samePersons : Bool) (sameIssue : Bool) : Bool :=
  (abatement && samePersons && sameIssue)

/-- Sufficient local test: fixing sameIssue = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem meritsActsReuseGate_blocked (abatement : Bool) (samePersons : Bool) :
    meritsActsReuseGate abatement samePersons false = false := by
  cases abatement <;> cases samePersons <;> decide

/-- Merits reuse distinct from extinguished procedural acts. -/
def proceduralActsExtinguished (abatement : Bool) (proceduralAct : Bool) : Bool :=
  (abatement && proceduralAct)

/-- Sufficient local test: fixing proceduralAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proceduralActsExtinguished_blocked (abatement : Bool) :
    proceduralActsExtinguished abatement false = false := by
  cases abatement <;> decide

/-- For outsiders only documentary force. -/
def extraneousMeritsDocumentOnly (abatement : Bool) (extraneousParty : Bool) (meritsAct : Bool) : Bool :=
  (abatement && extraneousParty && meritsAct)

/-- Sufficient local test: fixing meritsAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraneousMeritsDocumentOnly_blocked (abatement : Bool) (extraneousParty : Bool) :
    extraneousMeritsDocumentOnly abatement extraneousParty false = false := by
  cases abatement <;> cases extraneousParty <;> decide

end CanonLaw.BookVII.Canon1522
