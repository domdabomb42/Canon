import Std

namespace CanonLaw.BookIV.Canon1148

/- Canon 1148: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: specified conversion situation, form and support separately. -/
def retainOtherSpouseGate (initiallyUnbaptized : Bool) (multipleUnbaptizedSpouses : Bool) (catholicBaptism : Bool) (difficultRemainFirst : Bool) (otherSpousesDismissed : Bool) : Bool :=
  (initiallyUnbaptized && multipleUnbaptizedSpouses && catholicBaptism && difficultRemainFirst && otherSpousesDismissed)

/-- Sufficient local test: fixing otherSpousesDismissed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem retainOtherSpouseGate_blocked (initiallyUnbaptized : Bool) (multipleUnbaptizedSpouses : Bool) (catholicBaptism : Bool) (difficultRemainFirst : Bool) :
    retainOtherSpouseGate initiallyUnbaptized multipleUnbaptizedSpouses catholicBaptism difficultRemainFirst false = false := by
  cases initiallyUnbaptized <;> cases multipleUnbaptizedSpouses <;> cases catholicBaptism <;> cases difficultRemainFirst <;> decide

/-- p2: New marriage in legitimate form; observe applicable mixed-marriage and other legal requirements. -/
def convertMarriageFormDuty (caseUnder1148 : Bool) (baptismReceived : Bool) : Bool :=
  (caseUnder1148 && baptismReceived)

/-- Sufficient local test: fixing baptismReceived = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem convertMarriageFormDuty_blocked (caseUnder1148 : Bool) :
    convertMarriageFormDuty caseUnder1148 false = false := by
  cases caseUnder1148 <;> decide

/-- p3: Local ordinary must ensure sufficient support considering moral, social and economic circumstances and justice, charity and equity. -/
def dismissedSpouseSupportDuty (caseUnder1148 : Bool) (dismissedSpouses : Bool) : Bool :=
  (caseUnder1148 && dismissedSpouses)

/-- Sufficient local test: fixing dismissedSpouses = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissedSpouseSupportDuty_blocked (caseUnder1148 : Bool) :
    dismissedSpouseSupportDuty caseUnder1148 false = false := by
  cases caseUnder1148 <;> decide

end CanonLaw.BookIV.Canon1148
