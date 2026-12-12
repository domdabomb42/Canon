import Std

namespace CanonLaw.BookII.Canon514

/- Canon 514: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: at least annual meeting. -/
def annualConvocationDuty (pastoralCouncil : Bool) (noMeetingThisYear : Bool) : Bool :=
  (pastoralCouncil && noMeetingThisYear)

/-- Sufficient local test: fixing noMeetingThisYear = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem annualConvocationDuty_blocked (pastoralCouncil : Bool) :
    annualConvocationDuty pastoralCouncil false = false := by
  cases pastoralCouncil <;> decide

/-- [p1] Exclusive convocation, presidency and publication; council is consultative. -/
def pastoralCouncilBishopCompetence (diocesanBishop : Bool) : Bool :=
  diocesanBishop

end CanonLaw.BookII.Canon514
