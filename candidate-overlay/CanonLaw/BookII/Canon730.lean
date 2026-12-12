import Std

namespace CanonLaw.BookII.Canon730

/- Canon 730: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Imports c.684 §5; other transfer rules apply. -/
def crossTypeTransferGate (transferToOrFromReligiousInstituteOrSociety : Bool) (holySeePermission : Bool) : Bool :=
  (transferToOrFromReligiousInstituteOrSociety && holySeePermission)

/-- Sufficient local test: fixing holySeePermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem crossTypeTransferGate_blocked (transferToOrFromReligiousInstituteOrSociety : Bool) :
    crossTypeTransferGate transferToOrFromReligiousInstituteOrSociety false = false := by
  cases transferToOrFromReligiousInstituteOrSociety <;> decide

end CanonLaw.BookII.Canon730
