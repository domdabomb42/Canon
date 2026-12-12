import Std

namespace CanonLaw.BookI.Canon153

/- Canon 153: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: within six months; effective on vacancy; elapsed canonical time supplied. -/
def earlyTermProvisionGate (fixedTerm : Bool) (monthsRemaining : Nat) : Bool :=
  (fixedTerm && (decide (monthsRemaining ≤ 6)))

/-- §1: default invalidity, with §2 gate separate. -/
def nonvacantInvalidity (vacant : Bool) (permittedEarlyTermProvision : Bool) : Bool :=
  ((!vacant) && (!permittedEarlyTermProvision))

/-- Sufficient local test: fixing permittedEarlyTermProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonvacantInvalidity_blocked (vacant : Bool) :
    nonvacantInvalidity vacant true = false := by
  cases vacant <;> decide

/-- §1: later vacancy does not convalidate invalid provision; §2 lawful early provision distinct. -/
def subsequentVacancyNoCure (invalidNonvacantProvision : Bool) (laterVacancy : Bool) : Bool :=
  (invalidNonvacantProvision && laterVacancy)

/-- Sufficient local test: fixing laterVacancy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem subsequentVacancyNoCure_blocked (invalidNonvacantProvision : Bool) :
    subsequentVacancyNoCure invalidNonvacantProvision false = false := by
  cases invalidNonvacantProvision <;> decide

/-- §2: effects of permissible early provision start on vacancy. -/
def earlyProvisionEffective (lawfulEarlyProvision : Bool) (actualVacancy : Bool) : Bool :=
  (lawfulEarlyProvision && actualVacancy)

/-- Sufficient local test: fixing actualVacancy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem earlyProvisionEffective_blocked (lawfulEarlyProvision : Bool) :
    earlyProvisionEffective lawfulEarlyProvision false = false := by
  cases lawfulEarlyProvision <;> decide

/-- §3: promise by anyone produces no juridic effect. -/
def officePromiseNoEffect (promiseOfOffice : Bool) : Bool :=
  promiseOfOffice

end CanonLaw.BookI.Canon153
