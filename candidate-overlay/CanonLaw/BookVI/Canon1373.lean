import Std

namespace CanonLaw.BookVI.Canon1373

/- Canon 1373: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Statutory offence ground against Apostolic See or ordinary. -/
def incitementOffenceGround (publicIncitementHatredForOfficialAct : Bool) (provokesDisobedience : Bool) : Bool :=
  (publicIncitementHatredForOfficialAct || provokesDisobedience)

/-- Sufficient local test: fixing provokesDisobedience = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incitementOffenceGround_sufficient (publicIncitementHatredForOfficialAct : Bool) :
    incitementOffenceGround publicIncitementHatredForOfficialAct true = true := by
  cases publicIncitementHatredForOfficialAct <;> decide

end CanonLaw.BookVI.Canon1373
