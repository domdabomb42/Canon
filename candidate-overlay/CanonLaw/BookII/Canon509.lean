import Std

namespace CanonLaw.BookII.Canon509

/- Canon 509: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: administrator excluded; contrary privileges revoked. -/
def canonryConferralGate (diocesanBishop : Bool) (chapterHeard : Bool) : Bool :=
  (diocesanBishop && chapterHeard)

/-- Sufficient local test: fixing chapterHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem canonryConferralGate_blocked (diocesanBishop : Bool) :
    canonryConferralGate diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- §1: express revocation relevant to c.4. -/
def contraryPrivilegeRevoked (privilege : Bool) (contraryToConferralReservation : Bool) : Bool :=
  (privilege && contraryToConferralReservation)

/-- Sufficient local test: fixing contraryToConferralReservation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contraryPrivilegeRevoked_blocked (privilege : Bool) :
    contraryPrivilegeRevoked privilege false = false := by
  cases privilege <;> decide

/-- [p2] Candidate qualification, distinct from conferral competence. -/
def canonryCandidateQualification (priest : Bool) (soundDoctrine : Bool) (uprightLife : Bool) (laudableMinistry : Bool) : Bool :=
  (priest && soundDoctrine && uprightLife && laudableMinistry)

/-- Sufficient local test: fixing laudableMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem canonryCandidateQualification_blocked (priest : Bool) (soundDoctrine : Bool) (uprightLife : Bool) :
    canonryCandidateQualification priest soundDoctrine uprightLife false = false := by
  cases priest <;> cases soundDoctrine <;> cases uprightLife <;> decide

end CanonLaw.BookII.Canon509
