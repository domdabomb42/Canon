import Std

namespace CanonLaw.BookIV.Canon915

/- Canon 915: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Public admission prohibition; distinct from canon 916 conscience. -/
def nonAdmissionDuty (excommunicationOrInterdictImposedOrDeclared : Bool) (obstinateManifestGraveSin : Bool) : Bool :=
  (excommunicationOrInterdictImposedOrDeclared || obstinateManifestGraveSin)

/-- Sufficient local test: fixing obstinateManifestGraveSin = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonAdmissionDuty_sufficient (excommunicationOrInterdictImposedOrDeclared : Bool) :
    nonAdmissionDuty excommunicationOrInterdictImposedOrDeclared true = true := by
  cases excommunicationOrInterdictImposedOrDeclared <;> decide

end CanonLaw.BookIV.Canon915
