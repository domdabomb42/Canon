import Std

namespace CanonLaw.BookIV.Canon1034

/- Canon 1034: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: exception from candidacy admission rite. -/
def admissionException (receivedByVowsInClericalInstitute : Bool) : Bool :=
  receivedByVowsInClericalInstitute

/-- p1: Admission route subject to exemption in paragraph 2. -/
def admissionCandidacyGate (notExempt : Bool) (candidateHandwrittenSignedPetition : Bool) (authorityWrittenAcceptance : Bool) (admissionRite : Bool) : Bool :=
  (notExempt && candidateHandwrittenSignedPetition && authorityWrittenAcceptance && admissionRite)

/-- Sufficient local test: fixing admissionRite = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem admissionCandidacyGate_blocked (notExempt : Bool) (candidateHandwrittenSignedPetition : Bool) (authorityWrittenAcceptance : Bool) :
    admissionCandidacyGate notExempt candidateHandwrittenSignedPetition authorityWrittenAcceptance false = false := by
  cases notExempt <;> cases candidateHandwrittenSignedPetition <;> cases authorityWrittenAcceptance <;> decide

end CanonLaw.BookIV.Canon1034
