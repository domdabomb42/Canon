import Std

namespace CanonLaw.BookVII.Canon1739

/- Canon 1739: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Discretionary remedial options, not proof of validity of outcome. -/
def replacementOrModificationGate (competentRecourseSuperior : Bool) (caseWarrantsAction : Bool) (moreExpedient : Bool) : Bool :=
  (competentRecourseSuperior && caseWarrantsAction && moreExpedient)

/-- Sufficient local test: fixing moreExpedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem replacementOrModificationGate_blocked (competentRecourseSuperior : Bool) (caseWarrantsAction : Bool) :
    replacementOrModificationGate competentRecourseSuperior caseWarrantsAction false = false := by
  cases competentRecourseSuperior <;> cases caseWarrantsAction <;> decide

/-- Distinct remedial options, outcome discretionary as case warrants. -/
def confirmOrInvalidateOrRescindOrRevokeGate (competentRecourseSuperior : Bool) (caseWarrantsAction : Bool) : Bool :=
  (competentRecourseSuperior && caseWarrantsAction)

/-- Sufficient local test: fixing caseWarrantsAction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confirmOrInvalidateOrRescindOrRevokeGate_blocked (competentRecourseSuperior : Bool) :
    confirmOrInvalidateOrRescindOrRevokeGate competentRecourseSuperior false = false := by
  cases competentRecourseSuperior <;> decide

end CanonLaw.BookVII.Canon1739
