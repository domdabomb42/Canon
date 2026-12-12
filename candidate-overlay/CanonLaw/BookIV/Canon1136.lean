import Std

namespace CanonLaw.BookIV.Canon1136

/- Canon 1136: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Grave duty and primary right of integral education. -/
def parentEducationDuty (parents : Bool) : Bool :=
  parents

/-- Primary right as well as grave duty of physical/social/cultural/moral/religious education according to ability. -/
def parentalEducationRight (parent : Bool) : Bool :=
  parent

end CanonLaw.BookIV.Canon1136
