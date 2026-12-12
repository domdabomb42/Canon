import Std

namespace CanonLaw.BookI.Canon93

/- Canon 93: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ongoing dispensation ceases on privilege grounds or certain total cause cessation. -/
def successiveCessation (successive : Bool) (privilegeCessation : Bool) (certainTotalCauseCessation : Bool) : Bool :=
  (successive && (privilegeCessation || certainTotalCauseCessation))

/-- Sufficient local test: fixing successive = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem successiveCessation_blocked (privilegeCessation : Bool) (certainTotalCauseCessation : Bool) :
    successiveCessation false privilegeCessation certainTotalCauseCessation = false := by
  cases privilegeCessation <;> cases certainTotalCauseCessation <;> decide

/-- Sufficient local test: fixing successive = true, certainTotalCauseCessation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem successiveCessation_sufficient (privilegeCessation : Bool) :
    successiveCessation true privilegeCessation true = true := by
  cases privilegeCessation <;> decide

/-- Cessation based on motivating cause, distinct from privilege cessation grounds. -/
def certainCauseCessation (successiveApplication : Bool) (causeCessationCertain : Bool) (causeCessationTotal : Bool) : Bool :=
  (successiveApplication && causeCessationCertain && causeCessationTotal)

/-- Sufficient local test: fixing causeCessationTotal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem certainCauseCessation_blocked (successiveApplication : Bool) (causeCessationCertain : Bool) :
    certainCauseCessation successiveApplication causeCessationCertain false = false := by
  cases successiveApplication <;> cases causeCessationCertain <;> decide

end CanonLaw.BookI.Canon93
