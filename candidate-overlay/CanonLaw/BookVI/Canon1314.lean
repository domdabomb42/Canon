import Std

namespace CanonLaw.BookVI.Canon1314

/- Canon 1314: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ordinary penalty imposed; express wording necessary for automatic penalty. -/
def automaticPenaltyClassification (expresslyAutomaticInLawOrPrecept : Bool) : Bool :=
  expresslyAutomaticInLawOrPrecept

/-- Ordinary imposed penalty not binding until imposed. -/
def imposedPenaltyNotBindingYet (notExpresslyAutomatic : Bool) (notImposed : Bool) : Bool :=
  (notExpresslyAutomatic && notImposed)

/-- Sufficient local test: fixing notImposed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem imposedPenaltyNotBindingYet_blocked (notExpresslyAutomatic : Bool) :
    imposedPenaltyNotBindingYet notExpresslyAutomatic false = false := by
  cases notExpresslyAutomatic <;> decide

end CanonLaw.BookVI.Canon1314
