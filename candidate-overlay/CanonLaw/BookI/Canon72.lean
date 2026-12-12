import Std

namespace CanonLaw.BookI.Canon72

/- Canon 72: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- One extension, at most three canonical months; actual interval adjudicated, including fractional months. -/
def extensionPermitted (apostolic : Bool) (expired : Bool) (diocesanBishop : Bool) (justCause : Bool) (previouslyExtended : Bool) (withinThreeMonths : Bool) : Bool :=
  (apostolic && expired && diocesanBishop && justCause && (!previouslyExtended) && withinThreeMonths)

/-- Sufficient local test: fixing withinThreeMonths = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extensionPermitted_blocked (apostolic : Bool) (expired : Bool) (diocesanBishop : Bool) (justCause : Bool) (previouslyExtended : Bool) :
    extensionPermitted apostolic expired diocesanBishop justCause previouslyExtended false = false := by
  cases apostolic <;> cases expired <;> cases diocesanBishop <;> cases justCause <;> cases previouslyExtended <;> decide

end CanonLaw.BookI.Canon72
