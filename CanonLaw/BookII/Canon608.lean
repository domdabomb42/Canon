import Std

namespace CanonLaw.BookII.Canon608

/- Canon 608: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Legitimately established house under superior. -/
def houseResidenceDuty (religiousCommunity : Bool) : Bool :=
  religiousCommunity

/-- Oratory and Eucharistic celebration/reservation requirement. -/
def houseOratoryDuty (religiousHouse : Bool) : Bool :=
  religiousHouse

end CanonLaw.BookII.Canon608
