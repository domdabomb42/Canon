import Std

namespace CanonLaw.BookII.Canon428

/- Canon 428: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: preservation obligation. -/
def archiveTamperingProhibited (seeVacant : Bool) (removesDestroysOrAltersCurialDocument : Bool) : Bool :=
  (seeVacant && removesDestroysOrAltersCurialDocument)

/-- Sufficient local test: fixing removesDestroysOrAltersCurialDocument = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem archiveTamperingProhibited_blocked (seeVacant : Bool) :
    archiveTamperingProhibited seeVacant false = false := by
  cases seeVacant <;> decide

/-- [p1] No innovations while vacant. -/
def vacantSeeInnovationBar (seeVacant : Bool) (innovation : Bool) : Bool :=
  (seeVacant && innovation)

/-- Sufficient local test: fixing innovation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacantSeeInnovationBar_blocked (seeVacant : Bool) :
    vacantSeeInnovationBar seeVacant false = false := by
  cases seeVacant <;> decide

end CanonLaw.BookII.Canon428
