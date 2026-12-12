import Std

namespace CanonLaw.BookIV.Canon1226

/- Canon 1226: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Private chapel classification. -/
def privateChapelClassification (localOrdinaryPermission : Bool) (physicalPersonBenefit : Bool) (worshipPlace : Bool) : Bool :=
  (localOrdinaryPermission && physicalPersonBenefit && worshipPlace)

/-- Sufficient local test: fixing worshipPlace = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateChapelClassification_blocked (localOrdinaryPermission : Bool) (physicalPersonBenefit : Bool) :
    privateChapelClassification localOrdinaryPermission physicalPersonBenefit false = false := by
  cases localOrdinaryPermission <;> cases physicalPersonBenefit <;> decide

end CanonLaw.BookIV.Canon1226
