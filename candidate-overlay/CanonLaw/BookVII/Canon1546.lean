import Std

namespace CanonLaw.BookVII.Canon1546

/- Canon 1546: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: no duty to produce, separable extract exception. -/
def documentProductionExemption (dangerOfSpecifiedHarm : Bool) (secrecyViolationDanger : Bool) : Bool :=
  (dangerOfSpecifiedHarm || secrecyViolationDanger)

/-- Sufficient local test: fixing secrecyViolationDanger = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem documentProductionExemption_sufficient (dangerOfSpecifiedHarm : Bool) :
    documentProductionExemption dangerOfSpecifiedHarm true = true := by
  cases dangerOfSpecifiedHarm <;> decide

/-- p2: Judge may order partial production. -/
def safePartialDocumentOrder (safePartialCopyPossible : Bool) : Bool :=
  safePartialCopyPossible

end CanonLaw.BookVII.Canon1546
