import Std

namespace CanonLaw.BookII.Canon238

/- Canon 238: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: personality by law. -/
def seminaryPersonality (legitimatelyErectedSeminary : Bool) : Bool :=
  legitimatelyErectedSeminary

/-- [p2] Default representative subject to specific exception. -/
def rectorRepresentationDefault (rector : Bool) (contraryCompetentProvisionForMatter : Bool) : Bool :=
  (rector && (!contraryCompetentProvisionForMatter))

/-- Sufficient local test: fixing contraryCompetentProvisionForMatter = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rectorRepresentationDefault_blocked (rector : Bool) :
    rectorRepresentationDefault rector true = false := by
  cases rector <;> decide

end CanonLaw.BookII.Canon238
