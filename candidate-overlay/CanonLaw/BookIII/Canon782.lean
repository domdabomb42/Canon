import Std

namespace CanonLaw.BookIII.Canon782

/- Canon 782: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann781-792_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: supreme coordination. -/
def supremeMissionDirection (popeOrCollege : Bool) : Bool :=
  popeOrCollege

/-- [p2] Promote and support local missionary initiatives in solidarity with universal Church. -/
def bishopMissionPromotionDuty (bishop : Bool) : Bool :=
  bishop

end CanonLaw.BookIII.Canon782
