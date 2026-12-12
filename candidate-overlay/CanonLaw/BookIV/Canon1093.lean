import Std

namespace CanonLaw.BookIV.Canon1093

/- Canon 1093: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Defined origin and relationship of public propriety. -/
def publicProprietyBarrier (invalidMarriageWithCommonLife : Bool) (notoriousOrPublicConcubinage : Bool) (firstDegreeDirectRelative : Bool) (notDispensed : Bool) : Bool :=
  (notDispensed && firstDegreeDirectRelative && (invalidMarriageWithCommonLife || notoriousOrPublicConcubinage))

/-- Sufficient local test: fixing notDispensed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicProprietyBarrier_blocked (invalidMarriageWithCommonLife : Bool) (notoriousOrPublicConcubinage : Bool) (firstDegreeDirectRelative : Bool) :
    publicProprietyBarrier invalidMarriageWithCommonLife notoriousOrPublicConcubinage firstDegreeDirectRelative false = false := by
  cases invalidMarriageWithCommonLife <;> cases notoriousOrPublicConcubinage <;> cases firstDegreeDirectRelative <;> decide

/-- Sufficient local test: fixing notoriousOrPublicConcubinage = true, firstDegreeDirectRelative = true, notDispensed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicProprietyBarrier_sufficient (invalidMarriageWithCommonLife : Bool) :
    publicProprietyBarrier invalidMarriageWithCommonLife true true true = true := by
  cases invalidMarriageWithCommonLife <;> decide

end CanonLaw.BookIV.Canon1093
