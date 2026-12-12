import Std

namespace CanonLaw.BookVII.Canon1688

/- Canon 1688: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Documentary ground; party citation and defender participation still required. -/
def documentaryEvidenceGate (documentUncontested : Bool) (impedimentOrFormDefect : Bool) (noDispensationCertain : Bool) (invalidProxyMandate : Bool) : Bool :=
  (documentUncontested && ((impedimentOrFormDefect && noDispensationCertain) || invalidProxyMandate))

/-- Sufficient local test: fixing documentUncontested = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem documentaryEvidenceGate_blocked (impedimentOrFormDefect : Bool) (noDispensationCertain : Bool) (invalidProxyMandate : Bool) :
    documentaryEvidenceGate false impedimentOrFormDefect noDispensationCertain invalidProxyMandate = false := by
  cases impedimentOrFormDefect <;> cases noDispensationCertain <;> cases invalidProxyMandate <;> decide

/-- Sufficient local test: fixing documentUncontested = true, invalidProxyMandate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem documentaryEvidenceGate_sufficient (impedimentOrFormDefect : Bool) (noDispensationCertain : Bool) :
    documentaryEvidenceGate true impedimentOrFormDefect noDispensationCertain true = true := by
  cases impedimentOrFormDefect <;> cases noDispensationCertain <;> decide

end CanonLaw.BookVII.Canon1688
