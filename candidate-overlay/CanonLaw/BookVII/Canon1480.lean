import Std

namespace CanonLaw.BookVII.Canon1480

/- Canon 1480: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: ordinary may represent directly or through another. -/
def ordinaryRepresentationException (subjectJuridicPerson : Bool) (representativeAbsentOrNegligent : Bool) : Bool :=
  (subjectJuridicPerson && representativeAbsentOrNegligent)

/-- Sufficient local test: fixing representativeAbsentOrNegligent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryRepresentationException_blocked (subjectJuridicPerson : Bool) :
    ordinaryRepresentationException subjectJuridicPerson false = false := by
  cases subjectJuridicPerson <;> decide

/-- p1: Ordinary route. -/
def juridicPersonRepresentation (juridicPerson : Bool) (legitimateRepresentative : Bool) : Bool :=
  (juridicPerson && legitimateRepresentative)

/-- Sufficient local test: fixing legitimateRepresentative = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem juridicPersonRepresentation_blocked (juridicPerson : Bool) :
    juridicPersonRepresentation juridicPerson false = false := by
  cases juridicPerson <;> decide

end CanonLaw.BookVII.Canon1480
