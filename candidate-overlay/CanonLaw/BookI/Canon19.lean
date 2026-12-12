import Std

namespace CanonLaw.BookI.Canon19

/- Canon 19: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Nonpenal lacuna: analogies, equitable principles, Curial practice and common settled learned opinion; not an algorithm choosing result. -/
def gapResolutionRequired (expressRule : Bool) (custom : Bool) (penal : Bool) : Bool :=
  ((!expressRule) && (!custom) && (!penal))

/-- Sufficient local test: fixing penal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem gapResolutionRequired_blocked (expressRule : Bool) (custom : Bool) :
    gapResolutionRequired expressRule custom true = false := by
  cases expressRule <;> cases custom <;> decide

/-- Nonpenal lacuna triggers consideration of similar laws and equitable general legal principles. -/
def analogyAndEquityRequired (expressRule : Bool) (custom : Bool) (penal : Bool) : Bool :=
  ((!expressRule) && (!custom) && (!penal))

/-- Sufficient local test: fixing penal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem analogyAndEquityRequired_blocked (expressRule : Bool) (custom : Bool) :
    analogyAndEquityRequired expressRule custom true = false := by
  cases expressRule <;> cases custom <;> decide

/-- Nonpenal lacuna triggers Curial jurisprudence/practice and common constant learned opinion. -/
def curialAndLearnedPracticeRequired (expressRule : Bool) (custom : Bool) (penal : Bool) : Bool :=
  ((!expressRule) && (!custom) && (!penal))

/-- Sufficient local test: fixing penal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem curialAndLearnedPracticeRequired_blocked (expressRule : Bool) (custom : Bool) :
    curialAndLearnedPracticeRequired expressRule custom true = false := by
  cases expressRule <;> cases custom <;> decide

end CanonLaw.BookI.Canon19
