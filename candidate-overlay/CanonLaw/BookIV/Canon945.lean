import Std

namespace CanonLaw.BookIV.Canon945

/- Canon 945: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: may accept offering for application of Mass. -/
def massOfferingGate (priestCelebratesOrConcelebrates : Bool) : Bool :=
  priestCelebratesOrConcelebrates

/-- p2: Recommendation includes needy faithful; not conditioned on stipend. -/
def massWithoutOfferingRecommendation (priest : Bool) (intentionOfFaithful : Bool) : Bool :=
  (priest && intentionOfFaithful)

/-- Sufficient local test: fixing intentionOfFaithful = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem massWithoutOfferingRecommendation_blocked (priest : Bool) :
    massWithoutOfferingRecommendation priest false = false := by
  cases priest <;> decide

/-- Offering in approved practice for specific intention; other limitations remain. -/
def specificMassOfferingPermission (priestCelebratesOrConcelebrates : Bool) (specifiedIntention : Bool) (approvedPractice : Bool) : Bool :=
  (priestCelebratesOrConcelebrates && specifiedIntention && approvedPractice)

/-- Sufficient local test: fixing approvedPractice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specificMassOfferingPermission_blocked (priestCelebratesOrConcelebrates : Bool) (specifiedIntention : Bool) :
    specificMassOfferingPermission priestCelebratesOrConcelebrates specifiedIntention false = false := by
  cases priestCelebratesOrConcelebrates <;> cases specifiedIntention <;> decide

end CanonLaw.BookIV.Canon945
