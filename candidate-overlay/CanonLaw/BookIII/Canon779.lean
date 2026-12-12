import Std

namespace CanonLaw.BookIII.Canon779

/- Canon 779: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Effective methods adapted to learners. -/
def adaptedMethodsDuty (catecheticalInstruction : Bool) : Bool :=
  catecheticalInstruction

end CanonLaw.BookIII.Canon779
