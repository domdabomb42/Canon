import Std

namespace CanonLaw.BookI.Canon192

/- Canon 192: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Removal routes; contractual acquired rights reserved. -/
def removalRoute (lawfulCompetentDecree : Bool) (removalByLaw : Bool) : Bool :=
  (lawfulCompetentDecree || removalByLaw)

/-- Sufficient local test: fixing removalByLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem removalRoute_sufficient (lawfulCompetentDecree : Bool) :
    removalRoute lawfulCompetentDecree true = true := by
  cases lawfulCompetentDecree <;> decide

/-- Removal does not erase protected contract-derived rights. -/
def contractualRightsReserved (removal : Bool) (acquiredContractualRights : Bool) : Bool :=
  (removal && acquiredContractualRights)

/-- Sufficient local test: fixing acquiredContractualRights = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contractualRightsReserved_blocked (removal : Bool) :
    contractualRightsReserved removal false = false := by
  cases removal <;> decide

end CanonLaw.BookI.Canon192
