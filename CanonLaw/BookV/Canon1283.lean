import Std

namespace CanonLaw.BookV.Canon1283

/- Canon 1283: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Oath and inventory before beginning function. -/
def priorInventoryDuty (administratorBeforeFunction : Bool) : Bool :=
  administratorBeforeFunction

/-- n.1: oath before Ordinary or delegate. -/
def priorOathDuty (administratorBeforeFunction : Bool) : Bool :=
  administratorBeforeFunction

/-- n.2: signed, detailed, valued inventory; existing inventory reviewed. -/
def inventoryPreparationDuty (administratorBeforeFunction : Bool) : Bool :=
  administratorBeforeFunction

/-- n.3: copies in administration and curia; note changes in both. -/
def inventoryArchivingDuty (inventoryPreparedOrReviewed : Bool) : Bool :=
  inventoryPreparedOrReviewed

end CanonLaw.BookV.Canon1283
