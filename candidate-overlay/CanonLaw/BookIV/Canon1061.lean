import Std

namespace CanonLaw.BookIV.Canon1061

/- Canon 1061: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: rebuttable presumption. -/
def consummationPresumption (marriageCelebrated : Bool) (cohabitation : Bool) (contraryNotProven : Bool) : Bool :=
  (marriageCelebrated && cohabitation && contraryNotProven)

/-- Sufficient local test: fixing contraryNotProven = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consummationPresumption_blocked (marriageCelebrated : Bool) (cohabitation : Bool) :
    consummationPresumption marriageCelebrated cohabitation false = false := by
  cases marriageCelebrated <;> cases cohabitation <;> decide

/-- p1: Classifies valid baptized marriage lacking consummation. -/
def ratumTantumClassification (validMarriage : Bool) (bothBaptized : Bool) (notConsummated : Bool) : Bool :=
  (validMarriage && bothBaptized && notConsummated)

/-- Sufficient local test: fixing notConsummated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ratumTantumClassification_blocked (validMarriage : Bool) (bothBaptized : Bool) :
    ratumTantumClassification validMarriage bothBaptized false = false := by
  cases validMarriage <;> cases bothBaptized <;> decide

/-- p1: Classifies consummated marriage of baptized persons; procreative suitability not actual conception. -/
def ratumConsummatumClassification (validMarriage : Bool) (bothBaptized : Bool) (humanConjugalAct : Bool) (intrinsicallyProcreative : Bool) : Bool :=
  (validMarriage && bothBaptized && humanConjugalAct && intrinsicallyProcreative)

/-- Sufficient local test: fixing intrinsicallyProcreative = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ratumConsummatumClassification_blocked (validMarriage : Bool) (bothBaptized : Bool) (humanConjugalAct : Bool) :
    ratumConsummatumClassification validMarriage bothBaptized humanConjugalAct false = false := by
  cases validMarriage <;> cases bothBaptized <;> cases humanConjugalAct <;> decide

/-- p3: Putative marriage until both know nullity. -/
def putativeMarriageClassification (invalidMarriage : Bool) (oneCelebratedGoodFaith : Bool) (bothCertainOfNullity : Bool) : Bool :=
  (invalidMarriage && oneCelebratedGoodFaith && (!bothCertainOfNullity))

/-- Sufficient local test: fixing bothCertainOfNullity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem putativeMarriageClassification_blocked (invalidMarriage : Bool) (oneCelebratedGoodFaith : Bool) :
    putativeMarriageClassification invalidMarriage oneCelebratedGoodFaith true = false := by
  cases invalidMarriage <;> cases oneCelebratedGoodFaith <;> decide

end CanonLaw.BookIV.Canon1061
