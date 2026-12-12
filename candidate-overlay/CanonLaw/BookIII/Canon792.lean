import Std

namespace CanonLaw.BookIII.Canon792

/- Canon 792: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann781-792_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Reception and assistance. -/
def migrantPastoralSupportDuty (conferenceOfBishops : Bool) (personFromMissionLand : Bool) (workOrStudy : Bool) : Bool :=
  (conferenceOfBishops && personFromMissionLand && workOrStudy)

/-- Sufficient local test: fixing workOrStudy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem migrantPastoralSupportDuty_blocked (conferenceOfBishops : Bool) (personFromMissionLand : Bool) :
    migrantPastoralSupportDuty conferenceOfBishops personFromMissionLand false = false := by
  cases conferenceOfBishops <;> cases personFromMissionLand <;> decide

end CanonLaw.BookIII.Canon792
