import Std

namespace CanonLaw.BookVII.Canon1421

/- Canon 1421: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§2–3: ordinary lay appointment route; special marriage procedure separate. -/
def layJudgeAppointmentGate (conferencePermits : Bool) (layCandidate : Bool) (qualified : Bool) : Bool :=
  (conferencePermits && layCandidate && qualified)

/-- Sufficient local test: fixing qualified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layJudgeAppointmentGate_blocked (conferencePermits : Bool) (layCandidate : Bool) :
    layJudgeAppointmentGate conferencePermits layCandidate false = false := by
  cases conferencePermits <;> cases layCandidate <;> decide

/-- §3: general qualifications; appointment and special law separate. -/
def judgeQualificationGate (goodReputation : Bool) (doctorateOrLicentiateCanonLaw : Bool) : Bool :=
  (goodReputation && doctorateOrLicentiateCanonLaw)

/-- Sufficient local test: fixing doctorateOrLicentiateCanonLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem judgeQualificationGate_blocked (goodReputation : Bool) :
    judgeQualificationGate goodReputation false = false := by
  cases goodReputation <;> decide

/-- §2: ordinary route for one lay judge on college; amended marriage law separately. -/
def ordinaryLayCollegeRoute (layJudge : Bool) (conferencePermits : Bool) (necessary : Bool) : Bool :=
  (layJudge && conferencePermits && necessary)

/-- Sufficient local test: fixing necessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryLayCollegeRoute_blocked (layJudge : Bool) (conferencePermits : Bool) :
    ordinaryLayCollegeRoute layJudge conferencePermits false = false := by
  cases layJudge <;> cases conferencePermits <;> decide

/-- p1: Ordinary appointment rule; lay exception separately. -/
def diocesanClericJudgeAppointmentDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

end CanonLaw.BookVII.Canon1421
