import Std

namespace CanonLaw.BookIII.Canon809

/- Canon 809: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Qualified provision duty with academic autonomy. -/
def universityProvisionDuty (conferenceOfBishops : Bool) (possible : Bool) (expedient : Bool) : Bool :=
  (conferenceOfBishops && possible && expedient)

/-- Sufficient local test: fixing expedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universityProvisionDuty_blocked (conferenceOfBishops : Bool) (possible : Bool) :
    universityProvisionDuty conferenceOfBishops possible false = false := by
  cases conferenceOfBishops <;> cases possible <;> decide

/-- [main] Preserve disciplinary autonomy while taking Catholic doctrine into account. -/
def universityAutonomyRespectDuty (conference : Bool) (universityProvision : Bool) : Bool :=
  (conference && universityProvision)

/-- Sufficient local test: fixing universityProvision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universityAutonomyRespectDuty_blocked (conference : Bool) :
    universityAutonomyRespectDuty conference false = false := by
  cases conference <;> decide

end CanonLaw.BookIII.Canon809
