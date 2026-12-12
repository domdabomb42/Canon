import Std

namespace CanonLaw.BookIII.Canon793

/- Canon 793: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: right and duty. -/
def parentEducationRightAndDuty (parentOrSubstitute : Bool) : Bool :=
  parentOrSubstitute

/-- [p1] Choose suitable Catholic education considering local circumstances. -/
def catholicParentMeansChoiceDuty (catholicParent : Bool) (childrenEducation : Bool) : Bool :=
  (catholicParent && childrenEducation)

/-- Sufficient local test: fixing childrenEducation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicParentMeansChoiceDuty_blocked (catholicParent : Bool) :
    catholicParentMeansChoiceDuty catholicParent false = false := by
  cases catholicParent <;> decide

/-- [p2] Right to benefit from needed civil assistance, not a civil enforcement judgment. -/
def civilEducationAidRight (parent : Bool) (requiresCivilAid : Bool) (catholicEducation : Bool) : Bool :=
  (parent && requiresCivilAid && catholicEducation)

/-- Sufficient local test: fixing catholicEducation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilEducationAidRight_blocked (parent : Bool) (requiresCivilAid : Bool) :
    civilEducationAidRight parent requiresCivilAid false = false := by
  cases parent <;> cases requiresCivilAid <;> decide

end CanonLaw.BookIII.Canon793
