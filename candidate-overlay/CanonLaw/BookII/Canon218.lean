import Std

namespace CanonLaw.BookII.Canon218

/- Canon 218: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Qualified freedom of inquiry and expression. -/
def inquiryFreedomGate (sacredDiscipline : Bool) (expertise : Bool) (prudence : Bool) (submissionToMagisterium : Bool) : Bool :=
  (sacredDiscipline && expertise && prudence && submissionToMagisterium)

/-- Sufficient local test: fixing submissionToMagisterium = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem inquiryFreedomGate_blocked (sacredDiscipline : Bool) (expertise : Bool) (prudence : Bool) :
    inquiryFreedomGate sacredDiscipline expertise prudence false = false := by
  cases sacredDiscipline <;> cases expertise <;> cases prudence <;> decide

end CanonLaw.BookII.Canon218
