import Std

namespace CanonLaw.BookV.Canon1255

/- Canon 1255: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Capacity under law. -/
def propertyCapacity (universalChurch : Bool) (apostolicSee : Bool) (particularChurch : Bool) (otherEcclesiasticalJuridicPerson : Bool) : Bool :=
  (universalChurch || apostolicSee || particularChurch || otherEcclesiasticalJuridicPerson)

/-- Sufficient local test: fixing otherEcclesiasticalJuridicPerson = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem propertyCapacity_sufficient (universalChurch : Bool) (apostolicSee : Bool) (particularChurch : Bool) :
    propertyCapacity universalChurch apostolicSee particularChurch true = true := by
  cases universalChurch <;> cases apostolicSee <;> cases particularChurch <;> decide

end CanonLaw.BookV.Canon1255
