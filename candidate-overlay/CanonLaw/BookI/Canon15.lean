import Std

namespace CanonLaw.BookI.Canon15

/- Canon 15: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ignorance/error does not stop operation of such law, unless express provision. -/
def ignoranceNoBar (invalidatingOrDisqualifying : Bool) (expressOther : Bool) : Bool :=
  (invalidatingOrDisqualifying && (!expressOther))

/-- Sufficient local test: fixing expressOther = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ignoranceNoBar_blocked (invalidatingOrDisqualifying : Bool) :
    ignoranceNoBar invalidatingOrDisqualifying true = false := by
  cases invalidatingOrDisqualifying <;> decide

/-- §2: rebuttable presumption for non-notorious facts about others. -/
def presumedIgnorance (otherFact : Bool) (notNotorious : Bool) (contraryProven : Bool) : Bool :=
  (otherFact && notNotorious && (!contraryProven))

/-- Sufficient local test: fixing contraryProven = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presumedIgnorance_blocked (otherFact : Bool) (notNotorious : Bool) :
    presumedIgnorance otherFact notNotorious true = false := by
  cases otherFact <;> cases notNotorious <;> decide

/-- §2: lack of a presumption, not a presumption of knowledge. -/
def ignoranceNotPresumed (lawOrPenalty : Bool) (ownFact : Bool) (notoriousOtherFact : Bool) : Bool :=
  (lawOrPenalty || ownFact || notoriousOtherFact)

/-- Sufficient local test: fixing notoriousOtherFact = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ignoranceNotPresumed_sufficient (lawOrPenalty : Bool) (ownFact : Bool) :
    ignoranceNotPresumed lawOrPenalty ownFact true = true := by
  cases lawOrPenalty <;> cases ownFact <;> decide

end CanonLaw.BookI.Canon15
