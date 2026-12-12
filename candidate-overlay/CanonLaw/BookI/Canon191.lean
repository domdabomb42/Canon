import Std

namespace CanonLaw.BookI.Canon191

/- Canon 191: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default prior vacancy moment. -/
def oldOfficeVacancy (newCanonicalPossession : Bool) (lawOtherwise : Bool) (authorityOtherwise : Bool) : Bool :=
  (newCanonicalPossession && (!lawOtherwise) && (!authorityOtherwise))

/-- Sufficient local test: fixing authorityOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oldOfficeVacancy_blocked (newCanonicalPossession : Bool) (lawOtherwise : Bool) :
    oldOfficeVacancy newCanonicalPossession lawOtherwise true = false := by
  cases newCanonicalPossession <;> cases lawOtherwise <;> decide

/-- §2: old office remuneration until new canonical possession. -/
def priorRemunerationContinues (transfer : Bool) (notCanonicalPossessionNew : Bool) : Bool :=
  (transfer && notCanonicalPossessionNew)

/-- Sufficient local test: fixing notCanonicalPossessionNew = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem priorRemunerationContinues_blocked (transfer : Bool) :
    priorRemunerationContinues transfer false = false := by
  cases transfer <;> decide

end CanonLaw.BookI.Canon191
