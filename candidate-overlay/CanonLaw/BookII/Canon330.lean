import Std

namespace CanonLaw.BookII.Canon330

/- Canon 330: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Relation between the head and episcopal members; not an independent grant of governance. -/
def collegeUnity (romanPontiff : Bool) (episcopalSuccessor : Bool) : Bool :=
  (romanPontiff && episcopalSuccessor)

/-- Sufficient local test: fixing episcopalSuccessor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem collegeUnity_blocked (romanPontiff : Bool) :
    collegeUnity romanPontiff false = false := by
  cases romanPontiff <;> decide

end CanonLaw.BookII.Canon330
