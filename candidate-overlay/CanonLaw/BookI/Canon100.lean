import Std

namespace CanonLaw.BookI.Canon100

/- Canon 100: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Incola classification in place. -/
def resident (domicileHere : Bool) : Bool :=
  domicileHere

/-- Advena classification in place. -/
def temporaryResident (quasiDomicileHere : Bool) : Bool :=
  quasiDomicileHere

/-- Peregrinus classification; may require review in multiple-home cases. -/
def traveler (retainsSomeHome : Bool) (outsideAllRetainedHomes : Bool) : Bool :=
  (retainsSomeHome && outsideAllRetainedHomes)

/-- Sufficient local test: fixing outsideAllRetainedHomes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem traveler_blocked (retainsSomeHome : Bool) :
    traveler retainsSomeHome false = false := by
  cases retainsSomeHome <;> decide

/-- Vagus classification. -/
def transient (domicileAnywhere : Bool) (quasiDomicileAnywhere : Bool) : Bool :=
  ((!domicileAnywhere) && (!quasiDomicileAnywhere))

/-- Sufficient local test: fixing quasiDomicileAnywhere = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transient_blocked (domicileAnywhere : Bool) :
    transient domicileAnywhere true = false := by
  cases domicileAnywhere <;> decide

end CanonLaw.BookI.Canon100
