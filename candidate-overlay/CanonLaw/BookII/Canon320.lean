import Std

namespace CanonLaw.BookII.Canon320

/- Canon 320: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: suppression reserved to Holy See for associations it erected. -/
def holySeeExclusiveSuppression (erectedByHolySee : Bool) : Bool :=
  erectedByHolySee

/-- §3: mandatory prior hearing; competence and grounds separate. -/
def suppressionHearingGate (heardModeratorAndMajorOfficials : Bool) : Bool :=
  heardModeratorAndMajorOfficials

/-- [p2] Conference route distinct from Holy See. -/
def conferenceSuppressionGate (conferenceErected : Bool) (sameConference : Bool) (graveCause : Bool) : Bool :=
  (conferenceErected && sameConference && graveCause)

/-- Sufficient local test: fixing graveCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceSuppressionGate_blocked (conferenceErected : Bool) (sameConference : Bool) :
    conferenceSuppressionGate conferenceErected sameConference false = false := by
  cases conferenceErected <;> cases sameConference <;> decide

/-- [p2] Working reading: grave cause applies to both §2 routes; competent bishop identity supplied. -/
def bishopSuppressionGate (diocesanBishop : Bool) (graveCause : Bool) (bishopErected : Bool) (instituteApostolicIndult : Bool) (bishopConsent : Bool) : Bool :=
  (diocesanBishop && graveCause && (bishopErected || (instituteApostolicIndult && bishopConsent)))

/-- Sufficient local test: fixing graveCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopSuppressionGate_blocked (diocesanBishop : Bool) (bishopErected : Bool) (instituteApostolicIndult : Bool) (bishopConsent : Bool) :
    bishopSuppressionGate diocesanBishop false bishopErected instituteApostolicIndult bishopConsent = false := by
  cases diocesanBishop <;> cases bishopErected <;> cases instituteApostolicIndult <;> cases bishopConsent <;> decide

/-- Sufficient local test: fixing diocesanBishop = true, graveCause = true, bishopErected = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopSuppressionGate_sufficient (instituteApostolicIndult : Bool) (bishopConsent : Bool) :
    bishopSuppressionGate true true true instituteApostolicIndult bishopConsent = true := by
  cases instituteApostolicIndult <;> cases bishopConsent <;> decide

end CanonLaw.BookII.Canon320
