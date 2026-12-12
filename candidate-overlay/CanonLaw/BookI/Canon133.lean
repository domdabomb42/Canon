import Std

namespace CanonLaw.BookI.Canon133

/- Canon 133: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: excess of mandate as to matter or persons. -/
def noActByExcess (exceedsMatters : Bool) (exceedsPersons : Bool) : Bool :=
  (exceedsMatters || exceedsPersons)

/-- Sufficient local test: fixing exceedsPersons = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem noActByExcess_sufficient (exceedsMatters : Bool) :
    noActByExcess exceedsMatters true = true := by
  cases exceedsMatters <;> decide

/-- §2: manner alone matters when prescribed for validity. -/
def mannerExcess (differentManner : Bool) (prescribedForValidity : Bool) : Bool :=
  (differentManner && prescribedForValidity)

/-- Sufficient local test: fixing prescribedForValidity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mannerExcess_blocked (differentManner : Bool) :
    mannerExcess differentManner false = false := by
  cases differentManner <;> decide

end CanonLaw.BookI.Canon133
