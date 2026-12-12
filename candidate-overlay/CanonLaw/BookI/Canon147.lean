import Std

namespace CanonLaw.BookI.Canon147

/- Canon 147: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Recognized modes of canonical provision, competent authority supplied in classification. -/
def provisionRoute (freeConferral : Bool) (installationAfterPresentation : Bool) (confirmationAfterElection : Bool) (admissionAfterPostulation : Bool) (simpleElectionAcceptedNoConfirmation : Bool) : Bool :=
  (freeConferral || installationAfterPresentation || confirmationAfterElection || admissionAfterPostulation || simpleElectionAcceptedNoConfirmation)

/-- Sufficient local test: fixing simpleElectionAcceptedNoConfirmation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provisionRoute_sufficient (freeConferral : Bool) (installationAfterPresentation : Bool) (confirmationAfterElection : Bool) (admissionAfterPostulation : Bool) :
    provisionRoute freeConferral installationAfterPresentation confirmationAfterElection admissionAfterPostulation true = true := by
  cases freeConferral <;> cases installationAfterPresentation <;> cases confirmationAfterElection <;> cases admissionAfterPostulation <;> decide

end CanonLaw.BookI.Canon147
