import Std

namespace CanonLaw.BookII.Canon241

/- Canon 241: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1–2: local admission conditions; §3 testimony of prior superior separately required when applicable. -/
def admissionGate (qualifiedForPermanentMinistry : Bool) (judgedByBishop : Bool) (requiredDocuments : Bool) : Bool :=
  (qualifiedForPermanentMinistry && judgedByBishop && requiredDocuments)

/-- Sufficient local test: fixing requiredDocuments = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admissionGate_blocked (qualifiedForPermanentMinistry : Bool) (judgedByBishop : Bool) :
    admissionGate qualifiedForPermanentMinistry judgedByBishop false = false := by
  cases qualifiedForPermanentMinistry <;> cases judgedByBishop <;> decide

/-- [p2] Required before admission; distinct from substantive suitability. -/
def admissionDocumentsGate (baptismDocument : Bool) (confirmationDocument : Bool) (otherProgramDocuments : Bool) : Bool :=
  (baptismDocument && confirmationDocument && otherProgramDocuments)

/-- Sufficient local test: fixing otherProgramDocuments = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admissionDocumentsGate_blocked (baptismDocument : Bool) (confirmationDocument : Bool) :
    admissionDocumentsGate baptismDocument confirmationDocument false = false := by
  cases baptismDocument <;> cases confirmationDocument <;> decide

/-- [p3] Testimony of respective superior, especially grounds. -/
def priorDismissalTestimonyDuty (priorSeminaryOrInstituteDismissal : Bool) : Bool :=
  priorSeminaryOrInstituteDismissal

end CanonLaw.BookII.Canon241
