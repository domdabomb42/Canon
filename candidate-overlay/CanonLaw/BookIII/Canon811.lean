import Std

namespace CanonLaw.BookIII.Canon811

/- Canon 811: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: theological faculty/institute/chair provision. -/
def theologyChairDuty (catholicUniversity : Bool) : Bool :=
  catholicUniversity

/-- [p1] Provide theology faculty, institute or chair accessible to lay students. -/
def theologyInstructionForLaityDuty (competentAuthority : Bool) (catholicUniversity : Bool) : Bool :=
  (competentAuthority && catholicUniversity)

/-- Sufficient local test: fixing catholicUniversity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem theologyInstructionForLaityDuty_blocked (competentAuthority : Bool) :
    theologyInstructionForLaityDuty competentAuthority false = false := by
  cases competentAuthority <;> decide

/-- [p2] Provide theological classes addressing questions connected to other disciplines. -/
def disciplineLinkedTheologyClassesDuty (catholicUniversity : Bool) : Bool :=
  catholicUniversity

end CanonLaw.BookIII.Canon811
