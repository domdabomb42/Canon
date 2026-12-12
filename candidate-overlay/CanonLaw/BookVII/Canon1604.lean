import Std

namespace CanonLaw.BookVII.Canon1604

/- Canon 1604: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: absolute prohibition. -/
def offRecordInformationBar (informationGivenJudge : Bool) (outsideCaseActs : Bool) : Bool :=
  (informationGivenJudge && outsideCaseActs)

/-- Sufficient local test: fixing outsideCaseActs = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem offRecordInformationBar_blocked (informationGivenJudge : Bool) :
    offRecordInformationBar informationGivenJudge false = false := by
  cases informationGivenJudge <;> decide

/-- p2: Judge may order limited oral debate to clarify points. -/
def supplementalOralDebatePermission (writtenDiscussion : Bool) : Bool :=
  writtenDiscussion

end CanonLaw.BookVII.Canon1604
