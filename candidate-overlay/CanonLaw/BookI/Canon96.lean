import Std

namespace CanonLaw.BookI.Canon96

/- Canon 96: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Baptism establishes canonical personhood; no claim of Latin Church ascription. -/
def incorporatedAndPerson (baptized : Bool) : Bool :=
  baptized

/-- Exercise/attribution of Christian rights and duties subject to condition, communion and sanctions; personhood distinct. -/
def rightsDutiesGate (baptized : Bool) (communion : Bool) (properToCondition : Bool) (sanctionPrecludes : Bool) : Bool :=
  (baptized && communion && properToCondition && (!sanctionPrecludes))

/-- Sufficient local test: fixing sanctionPrecludes = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rightsDutiesGate_blocked (baptized : Bool) (communion : Bool) (properToCondition : Bool) :
    rightsDutiesGate baptized communion properToCondition true = false := by
  cases baptized <;> cases communion <;> cases properToCondition <;> decide

end CanonLaw.BookI.Canon96
