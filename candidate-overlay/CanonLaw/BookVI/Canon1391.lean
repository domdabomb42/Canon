import Std

namespace CanonLaw.BookVI.Canon1391

/- Canon 1391: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 3: specific offence ground. -/
def falsePublicDocumentOffenceGround (publicEcclesiasticalDocument : Bool) (assertsFalsehood : Bool) : Bool :=
  (publicEcclesiasticalDocument && assertsFalsehood)

/-- Sufficient local test: fixing assertsFalsehood = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem falsePublicDocumentOffenceGround_blocked (publicEcclesiasticalDocument : Bool) :
    falsePublicDocumentOffenceGround publicEcclesiasticalDocument false = false := by
  cases publicEcclesiasticalDocument <;> decide

/-- Distinct public-document offence alternatives. -/
def falseOrMutilatedPublicDocumentGround (makesFalsePublicEcclesiasticalDocument : Bool) (altersDestroysConcealsGenuinePublicDocument : Bool) (usesFalseOrAlteredPublicDocument : Bool) : Bool :=
  (makesFalsePublicEcclesiasticalDocument || altersDestroysConcealsGenuinePublicDocument || usesFalseOrAlteredPublicDocument)

/-- Sufficient local test: fixing usesFalseOrAlteredPublicDocument = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem falseOrMutilatedPublicDocumentGround_sufficient (makesFalsePublicEcclesiasticalDocument : Bool) (altersDestroysConcealsGenuinePublicDocument : Bool) :
    falseOrMutilatedPublicDocumentGround makesFalsePublicEcclesiasticalDocument altersDestroysConcealsGenuinePublicDocument true = true := by
  cases makesFalsePublicEcclesiasticalDocument <;> cases altersDestroysConcealsGenuinePublicDocument <;> decide

/-- Other document use offence. -/
def otherFalseDocumentUseGround (ecclesiasticalMatter : Bool) (usesOtherFalseOrAlteredDocument : Bool) : Bool :=
  (ecclesiasticalMatter && usesOtherFalseOrAlteredDocument)

/-- Sufficient local test: fixing usesOtherFalseOrAlteredDocument = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherFalseDocumentUseGround_blocked (ecclesiasticalMatter : Bool) :
    otherFalseDocumentUseGround ecclesiasticalMatter false = false := by
  cases ecclesiasticalMatter <;> decide

end CanonLaw.BookVI.Canon1391
