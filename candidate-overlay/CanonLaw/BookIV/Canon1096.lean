import Std

namespace CanonLaw.BookIV.Canon1096

/- Canon 1096: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: ignorance of essential marriage nature not presumed. -/
def ignoranceNonPresumption (afterPuberty : Bool) : Bool :=
  afterPuberty

/-- §1: minimum knowledge at consent; not actual fertility requirement. -/
def minimumMarriageKnowledgeGate (permanentPartnership : Bool) (manWoman : Bool) (procreativeOrientation : Bool) (someSexualCooperation : Bool) : Bool :=
  (permanentPartnership && manWoman && procreativeOrientation && someSexualCooperation)

/-- Sufficient local test: fixing someSexualCooperation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem minimumMarriageKnowledgeGate_blocked (permanentPartnership : Bool) (manWoman : Bool) (procreativeOrientation : Bool) :
    minimumMarriageKnowledgeGate permanentPartnership manWoman procreativeOrientation false = false := by
  cases permanentPartnership <;> cases manWoman <;> cases procreativeOrientation <;> decide

/-- §2: absence of presumption, not proof of knowledge. -/
def ignoranceNotPresumedAfterPuberty (afterPuberty : Bool) : Bool :=
  afterPuberty

end CanonLaw.BookIV.Canon1096
