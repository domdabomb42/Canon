import Std

namespace CanonLaw.BookI.Canon138

/- Canon 138: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Default interpretation breadth for executive power. -/
def broadInterpretation (ordinaryExecutive : Bool) (delegatedAllCases : Bool) : Bool :=
  (ordinaryExecutive || delegatedAllCases)

/-- Sufficient local test: fixing delegatedAllCases = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem broadInterpretation_sufficient (ordinaryExecutive : Bool) :
    broadInterpretation ordinaryExecutive true = true := by
  cases ordinaryExecutive <;> decide

/-- Other executive power interpreted strictly. -/
def strictInterpretation (executivePower : Bool) (ordinary : Bool) (delegatedAllCases : Bool) : Bool :=
  (executivePower && (!(ordinary || delegatedAllCases)))

/-- Sufficient local test: fixing delegatedAllCases = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem strictInterpretation_blocked (executivePower : Bool) (ordinary : Bool) :
    strictInterpretation executivePower ordinary true = false := by
  cases executivePower <;> cases ordinary <;> decide

/-- Implied grant of what is necessary to exercise delegated power, not unrestricted incidental powers. -/
def necessaryIncidentalPower (delegatedPower : Bool) (indispensableToExercise : Bool) : Bool :=
  (delegatedPower && indispensableToExercise)

/-- Sufficient local test: fixing indispensableToExercise = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem necessaryIncidentalPower_blocked (delegatedPower : Bool) :
    necessaryIncidentalPower delegatedPower false = false := by
  cases delegatedPower <;> decide

end CanonLaw.BookI.Canon138
