import Std

namespace CanonLaw.BookI.Canon144

/- Canon 144: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: supplied power in factual/legal common error or positive probable doubt; §2 specified faculties are modeled separately. -/
def suppliedExecutivePower (commonError : Bool) (positiveProbableDoubt : Bool) : Bool :=
  (commonError || positiveProbableDoubt)

/-- Sufficient local test: fixing positiveProbableDoubt = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suppliedExecutivePower_sufficient (commonError : Bool) :
    suppliedExecutivePower commonError true = true := by
  cases commonError <;> decide

/-- §2: only faculties cc.882,883,966,1111 §1; positive/probable doubt or common error of fact/law. -/
def specifiedFacultySupplied (listedFaculty : Bool) (commonError : Bool) (factOrLaw : Bool) (positiveProbableDoubt : Bool) : Bool :=
  (listedFaculty && factOrLaw && (commonError || positiveProbableDoubt))

/-- Sufficient local test: fixing factOrLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specifiedFacultySupplied_blocked (listedFaculty : Bool) (commonError : Bool) (positiveProbableDoubt : Bool) :
    specifiedFacultySupplied listedFaculty commonError false positiveProbableDoubt = false := by
  cases listedFaculty <;> cases commonError <;> cases positiveProbableDoubt <;> decide

/-- Sufficient local test: fixing listedFaculty = true, factOrLaw = true, positiveProbableDoubt = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specifiedFacultySupplied_sufficient (commonError : Bool) :
    specifiedFacultySupplied true commonError true true = true := by
  cases commonError <;> decide

end CanonLaw.BookI.Canon144
