import Std

namespace CanonLaw.BookI.Canon110

/- Canon 110: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Civil-law adoption gives canonical child relationship to adopters. -/
def adoptiveChild (adoptedUnderCivilLaw : Bool) : Bool :=
  adoptedUnderCivilLaw

end CanonLaw.BookI.Canon110
