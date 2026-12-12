import Std

namespace CanonLaw.BookVII.Canon1417

/- Canon 1417: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: judge may continue. -/
def holySeeRecourseNoSuspension (recourseToHolySee : Bool) (notAppeal : Bool) (notCaseCalledByHolySee : Bool) : Bool :=
  (recourseToHolySee && notAppeal && notCaseCalledByHolySee)

/-- Sufficient local test: fixing notCaseCalledByHolySee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem holySeeRecourseNoSuspension_blocked (recourseToHolySee : Bool) (notAppeal : Bool) :
    holySeeRecourseNoSuspension recourseToHolySee notAppeal false = false := by
  cases recourseToHolySee <;> cases notAppeal <;> decide

/-- §1: any trial grade or stage. -/
def holySeeCaseIntroductionRight (faithful : Bool) (ownContentiousOrPenalCase : Bool) : Bool :=
  (faithful && ownContentiousOrPenalCase)

/-- Sufficient local test: fixing ownContentiousOrPenalCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem holySeeCaseIntroductionRight_blocked (faithful : Bool) :
    holySeeCaseIntroductionRight faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookVII.Canon1417
