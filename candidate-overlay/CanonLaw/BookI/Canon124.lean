import Std

namespace CanonLaw.BookI.Canon124

/- Canon 124: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann124-128_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: jointly necessary local conditions; not immunity from invalidity under other laws. -/
def validityPrerequisites (qualifiedActor : Bool) (essentials : Bool) (validityFormalities : Bool) : Bool :=
  (qualifiedActor && essentials && validityFormalities)

/-- Sufficient local test: fixing validityFormalities = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem validityPrerequisites_blocked (qualifiedActor : Bool) (essentials : Bool) :
    validityPrerequisites qualifiedActor essentials false = false := by
  cases qualifiedActor <;> cases essentials <;> decide

/-- §2: rebuttable validity presumption, not proof of actual validity. -/
def validityPresumption (externalElementsCorrect : Bool) : Bool :=
  externalElementsCorrect

end CanonLaw.BookI.Canon124
