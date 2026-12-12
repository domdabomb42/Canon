import Std

namespace CanonLaw.BookVII.Canon1474

/- Canon 1474: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: authenticated acts to higher tribunal. -/
def appealAuthenticatedCopyDuty (appeal : Bool) : Bool :=
  appeal

/-- p2: Faithful translation required. -/
def appealTranslationDuty (appeal : Bool) (actsLanguageUnknownToHigherTribunal : Bool) : Bool :=
  (appeal && actsLanguageUnknownToHigherTribunal)

/-- Sufficient local test: fixing actsLanguageUnknownToHigherTribunal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appealTranslationDuty_blocked (appeal : Bool) :
    appealTranslationDuty appeal false = false := by
  cases appeal <;> decide

end CanonLaw.BookVII.Canon1474
