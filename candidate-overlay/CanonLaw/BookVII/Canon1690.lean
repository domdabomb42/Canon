import Std

namespace CanonLaw.BookVII.Canon1690

/- Canon 1690: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ordinary procedure on remand rather than confirmation. -/
def documentaryRemandDuty (secondInstance : Bool) (documentaryConfirmationNotWarranted : Bool) : Bool :=
  (secondInstance && documentaryConfirmationNotWarranted)

/-- Sufficient local test: fixing documentaryConfirmationNotWarranted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem documentaryRemandDuty_blocked (secondInstance : Bool) :
    documentaryRemandDuty secondInstance false = false := by
  cases secondInstance <;> decide

/-- Procedural safeguards preceding confirmation or remand. -/
def documentaryAppealSafeguards (secondInstance : Bool) (bondDefenderIntervenes : Bool) (partiesHeard : Bool) : Bool :=
  (secondInstance && bondDefenderIntervenes && partiesHeard)

/-- Sufficient local test: fixing partiesHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem documentaryAppealSafeguards_blocked (secondInstance : Bool) (bondDefenderIntervenes : Bool) :
    documentaryAppealSafeguards secondInstance bondDefenderIntervenes false = false := by
  cases secondInstance <;> cases bondDefenderIntervenes <;> decide

end CanonLaw.BookVII.Canon1690
