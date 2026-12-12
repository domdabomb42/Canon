import Std

namespace CanonLaw.BookVII.Canon1602

/- Canon 1602: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exception to written briefs. -/
def oralDebateInsteadOfBriefsGate (judgeDeemsSufficient : Bool) (partiesConsent : Bool) : Bool :=
  (judgeDeemsSufficient && partiesConsent)

/-- Sufficient local test: fixing partiesConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralDebateInsteadOfBriefsGate_blocked (judgeDeemsSufficient : Bool) :
    oralDebateInsteadOfBriefsGate judgeDeemsSufficient false = false := by
  cases judgeDeemsSufficient <;> decide

/-- p2: Prior judicial permission, with secrecy obligations unaffected. -/
def briefPrintingPermissionRequired (printingBriefsWithPrincipalDocuments : Bool) : Bool :=
  printingBriefsWithPrincipalDocuments

/-- p3: Observe tribunal length, copy and related requirements. -/
def briefFormatComplianceDuty (defenseBriefSubmitted : Bool) : Bool :=
  defenseBriefSubmitted

end CanonLaw.BookVII.Canon1602
