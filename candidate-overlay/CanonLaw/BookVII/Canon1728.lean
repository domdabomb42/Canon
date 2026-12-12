import Std

namespace CanonLaw.BookVII.Canon1728

/- Canon 1728: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: no confession obligation or oath. -/
def compelledConfessionBar (accusedInPenalTrial : Bool) : Bool :=
  accusedInPenalTrial

/-- p1: Apply general and ordinary contentious rules subject to special title and nature; public-good norms also apply. -/
def ordinaryRulesPenalApplication (penalTrial : Bool) (naturePermits : Bool) (noSpecialContraryRule : Bool) : Bool :=
  (penalTrial && naturePermits && noSpecialContraryRule)

/-- Sufficient local test: fixing noSpecialContraryRule = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryRulesPenalApplication_blocked (penalTrial : Bool) (naturePermits : Bool) :
    ordinaryRulesPenalApplication penalTrial naturePermits false = false := by
  cases penalTrial <;> cases naturePermits <;> decide

/-- p1: Observe special rules for public-good cases. -/
def penalPublicGoodNormDuty (penalTrial : Bool) : Bool :=
  penalTrial

/-- Independent prohibition of oath administration. -/
def accusedOathAdministrationBar (accusedInPenalTrial : Bool) : Bool :=
  accusedInPenalTrial

end CanonLaw.BookVII.Canon1728
