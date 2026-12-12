import Std

namespace CanonLaw.BookII.Canon228

/- Canon 228: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: qualification for admission to lawful offices/functions, not appointment. -/
def layOfficeEligibility (layFaithful : Bool) (suitable : Bool) (legallyExercisable : Bool) : Bool :=
  (layFaithful && suitable && legallyExercisable)

/-- Sufficient local test: fixing legallyExercisable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layOfficeEligibility_blocked (layFaithful : Bool) (suitable : Bool) :
    layOfficeEligibility layFaithful suitable false = false := by
  cases layFaithful <;> cases suitable <;> decide

/-- §2: qualification for assisting pastors as experts or advisers. -/
def expertAdvisorEligibility (layFaithful : Bool) (knowledge : Bool) (prudence : Bool) (integrity : Bool) (accordingToLaw : Bool) : Bool :=
  (layFaithful && knowledge && prudence && integrity && accordingToLaw)

/-- Sufficient local test: fixing accordingToLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expertAdvisorEligibility_blocked (layFaithful : Bool) (knowledge : Bool) (prudence : Bool) (integrity : Bool) :
    expertAdvisorEligibility layFaithful knowledge prudence integrity false = false := by
  cases layFaithful <;> cases knowledge <;> cases prudence <;> cases integrity <;> decide

end CanonLaw.BookII.Canon228
