import Std

namespace CanonLaw.BookVII.Canon1595

/- Canon 1595: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: expenses caused and indemnity if needed. -/
def absenceExpenseDuty (absent : Bool) (noProvedJustImpediment : Bool) : Bool :=
  (absent && noProvedJustImpediment)

/-- Sufficient local test: fixing noProvedJustImpediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absenceExpenseDuty_blocked (absent : Bool) :
    absenceExpenseDuty absent false = false := by
  cases absent <;> decide

/-- p2: Joint and several responsibility for litigation costs. -/
def bothAbsentJointExpenseDuty (bothPartiesAbsent : Bool) : Bool :=
  bothPartiesAbsent

/-- Compensate other party if necessary, in addition to expenses caused by absence. -/
def absenceIndemnificationDuty (absent : Bool) (noProvedJustImpediment : Bool) (indemnityNecessary : Bool) : Bool :=
  (absent && noProvedJustImpediment && indemnityNecessary)

/-- Sufficient local test: fixing indemnityNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absenceIndemnificationDuty_blocked (absent : Bool) (noProvedJustImpediment : Bool) :
    absenceIndemnificationDuty absent noProvedJustImpediment false = false := by
  cases absent <;> cases noProvedJustImpediment <;> decide

end CanonLaw.BookVII.Canon1595
