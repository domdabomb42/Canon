import Std

namespace CanonLaw.BookIII.Canon752

/- Canon 752: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann747-755_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Submission distinct from assent of faith. -/
def religiousSubmissionDuty (authenticPopeOrCollegeTeaching : Bool) (faithOrMorals : Bool) : Bool :=
  (authenticPopeOrCollegeTeaching && faithOrMorals)

/-- Sufficient local test: fixing faithOrMorals = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousSubmissionDuty_blocked (authenticPopeOrCollegeTeaching : Bool) :
    religiousSubmissionDuty authenticPopeOrCollegeTeaching false = false := by
  cases authenticPopeOrCollegeTeaching <;> decide

/-- Avoidance consequence separate from type of assent. -/
def contraryTeachingAvoidance (authenticPopeOrCollegeTeaching : Bool) (faithOrMorals : Bool) (contraryTeaching : Bool) : Bool :=
  (authenticPopeOrCollegeTeaching && faithOrMorals && contraryTeaching)

/-- Sufficient local test: fixing contraryTeaching = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contraryTeachingAvoidance_blocked (authenticPopeOrCollegeTeaching : Bool) (faithOrMorals : Bool) :
    contraryTeachingAvoidance authenticPopeOrCollegeTeaching faithOrMorals false = false := by
  cases authenticPopeOrCollegeTeaching <;> cases faithOrMorals <;> decide

end CanonLaw.BookIII.Canon752
