import Std

namespace CanonLaw.BookI.Canon167

/- Canon 167: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: proxy/postal vote exception. -/
def proxyGate (legitimateStatutesPermit : Bool) : Bool :=
  legitimateStatutesPermit

/-- §2: tellers must seek written vote. -/
def sickElectorWrittenVote (inHouse : Bool) (absentBecauseIll : Bool) : Bool :=
  (inHouse && absentBecauseIll)

/-- Sufficient local test: fixing absentBecauseIll = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sickElectorWrittenVote_blocked (inHouse : Bool) :
    sickElectorWrittenVote inHouse false = false := by
  cases inHouse <;> decide

/-- §1: in-person vote right, postal/proxy exception separately. -/
def presentElectorVoteRight (legitimateConvocation : Bool) (member : Bool) (presentSpecifiedDayPlace : Bool) : Bool :=
  (legitimateConvocation && member && presentSpecifiedDayPlace)

/-- Sufficient local test: fixing presentSpecifiedDayPlace = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presentElectorVoteRight_blocked (legitimateConvocation : Bool) (member : Bool) :
    presentElectorVoteRight legitimateConvocation member false = false := by
  cases legitimateConvocation <;> cases member <;> decide

end CanonLaw.BookI.Canon167
