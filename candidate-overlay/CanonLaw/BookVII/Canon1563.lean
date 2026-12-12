import Std

namespace CanonLaw.BookVII.Canon1563

/- Canon 1563: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ascertain identity, relationships and sources of knowledge. -/
def identityInquiryDuty (witnessExamination : Bool) : Bool :=
  witnessExamination

/-- Ask precise source and time of acquired knowledge. -/
def witnessKnowledgeInquiryDuty (caseSpecificQuestion : Bool) : Bool :=
  caseSpecificQuestion

end CanonLaw.BookVII.Canon1563
