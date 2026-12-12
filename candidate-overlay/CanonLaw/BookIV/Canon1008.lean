import Std

namespace CanonLaw.BookIV.Canon1008

/- Canon 1008: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Indelible character and ministerial status under amended canon. -/
def ordersCharacter (validSacredOrders : Bool) : Bool :=
  validSacredOrders

/-- Ordination constitutes sacred minister with indelible character and mission of service; actual office not inferred. -/
def sacredMinisterConstitution (validSacredOrders : Bool) : Bool :=
  validSacredOrders

end CanonLaw.BookIV.Canon1008
