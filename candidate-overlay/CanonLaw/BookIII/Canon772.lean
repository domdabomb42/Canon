import Std

namespace CanonLaw.BookIII.Canon772

/- Canon 772: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: conference norms. -/
def broadcastNormDuty (broadcastChristianDoctrine : Bool) : Bool :=
  broadcastChristianDoctrine

/-- [p1] Local preaching norms bind all relevant preachers. -/
def diocesanPreachingNormDuty (preaching : Bool) (diocesanNormApplicable : Bool) : Bool :=
  (preaching && diocesanNormApplicable)

/-- Sufficient local test: fixing diocesanNormApplicable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanPreachingNormDuty_blocked (preaching : Bool) :
    diocesanPreachingNormDuty preaching false = false := by
  cases preaching <;> decide

end CanonLaw.BookIII.Canon772
