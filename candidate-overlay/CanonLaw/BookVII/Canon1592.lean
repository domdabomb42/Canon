import Std

namespace CanonLaw.BookVII.Canon1592

/- Canon 1592: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: absent declaration and proceed. -/
def respondentAbsenceDeclarationGate (noAppearanceOrResponse : Bool) (noSuitableExcuse : Bool) (timelyLegitimateCitationReached : Bool) : Bool :=
  (noAppearanceOrResponse && noSuitableExcuse && timelyLegitimateCitationReached)

/-- Sufficient local test: fixing timelyLegitimateCitationReached = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem respondentAbsenceDeclarationGate_blocked (noAppearanceOrResponse : Bool) (noSuitableExcuse : Bool) :
    respondentAbsenceDeclarationGate noAppearanceOrResponse noSuitableExcuse false = false := by
  cases noAppearanceOrResponse <;> cases noSuitableExcuse <;> decide

/-- p2: Necessary citation safeguard. -/
def absenceDecreeCitationGate (legitimateCitationReachedRespondent : Bool) (timelyReceiptCertain : Bool) : Bool :=
  (legitimateCitationReachedRespondent && timelyReceiptCertain)

/-- Sufficient local test: fixing timelyReceiptCertain = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absenceDecreeCitationGate_blocked (legitimateCitationReachedRespondent : Bool) :
    absenceDecreeCitationGate legitimateCitationReachedRespondent false = false := by
  cases legitimateCitationReachedRespondent <;> decide

end CanonLaw.BookVII.Canon1592
