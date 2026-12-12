import Std

namespace CanonLaw.BookII.Canon614

/- Canon 614: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Association does not abolish own governance. -/
def ownGovernancePreserved (nunsMonastery : Bool) (associatedMensInstitute : Bool) : Bool :=
  (nunsMonastery && associatedMensInstitute)

/-- Sufficient local test: fixing associatedMensInstitute = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownGovernancePreserved_blocked (nunsMonastery : Bool) :
    ownGovernancePreserved nunsMonastery false = false := by
  cases nunsMonastery <;> decide

/-- Mutual rights and duties must be specified for spiritual benefit. -/
def associatedMonasteriesMutualRightsDuty (associatedNunsMonastery : Bool) : Bool :=
  associatedNunsMonastery

end CanonLaw.BookII.Canon614
