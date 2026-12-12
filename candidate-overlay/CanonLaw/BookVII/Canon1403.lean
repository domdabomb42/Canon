import Std

namespace CanonLaw.BookVII.Canon1403

/- Canon 1403: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: general Code applies in specified cases. -/
def canonizationCodeApplicability (specialPontificalLawRefers : Bool) (normApplicableByNature : Bool) : Bool :=
  (specialPontificalLawRefers || normApplicableByNature)

/-- Sufficient local test: fixing normApplicableByNature = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem canonizationCodeApplicability_sufficient (specialPontificalLawRefers : Bool) :
    canonizationCodeApplicability specialPontificalLawRefers true = true := by
  cases specialPontificalLawRefers <;> decide

/-- §1: special pontifical law governs; supplemental Code applicability separate. -/
def specialCanonizationLawScope (canonizationCause : Bool) : Bool :=
  canonizationCause

end CanonLaw.BookVII.Canon1403
