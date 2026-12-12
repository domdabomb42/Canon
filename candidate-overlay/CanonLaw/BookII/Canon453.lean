import Std

namespace CanonLaw.BookII.Canon453

/- Canon 453: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Annual minimum; other circumstances separate. -/
def annualPlenaryRequirement (conferenceOfBishops : Bool) (yearHasNoPlenary : Bool) : Bool :=
  (conferenceOfBishops && yearHasNoPlenary)

/-- Sufficient local test: fixing yearHasNoPlenary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem annualPlenaryRequirement_blocked (conferenceOfBishops : Bool) :
    annualPlenaryRequirement conferenceOfBishops false = false := by
  cases conferenceOfBishops <;> decide

/-- Extra meetings as circumstances demand, not only annual minimum. -/
def additionalPlenaryDuty (conferenceOfBishops : Bool) (circumstancesRequire : Bool) : Bool :=
  (conferenceOfBishops && circumstancesRequire)

/-- Sufficient local test: fixing circumstancesRequire = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalPlenaryDuty_blocked (conferenceOfBishops : Bool) :
    additionalPlenaryDuty conferenceOfBishops false = false := by
  cases conferenceOfBishops <;> decide

end CanonLaw.BookII.Canon453
