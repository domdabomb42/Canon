import Std

namespace CanonLaw.BookVII.Canon1531

/- Canon 1531: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Respond and tell whole truth, subject to applicable exceptions. -/
def partyTruthDuty (legitimatelyQuestioned : Bool) : Bool :=
  legitimatelyQuestioned

/-- p2: Judge evaluates evidentiary inference; no automatic admission. -/
def partyRefusalInferenceDiscretion (partyRefusesResponse : Bool) : Bool :=
  partyRefusesResponse

/-- p1: Response and full truth subject to specific procedural exceptions. -/
def legitimateQuestionTruthDuty (partyLegitimatelyQuestioned : Bool) : Bool :=
  partyLegitimatelyQuestioned

end CanonLaw.BookVII.Canon1531
