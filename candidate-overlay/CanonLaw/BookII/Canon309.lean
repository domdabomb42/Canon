import Std

namespace CanonLaw.BookII.Canon309

/- Canon 309: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Rights to internal norms, meetings and officers; not blanket external power. -/
def internalGovernanceRights (legitimatelyEstablished : Bool) (accordingToLawAndStatutes : Bool) : Bool :=
  (legitimatelyEstablished && accordingToLawAndStatutes)

/-- Sufficient local test: fixing accordingToLawAndStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem internalGovernanceRights_blocked (legitimatelyEstablished : Bool) :
    internalGovernanceRights legitimatelyEstablished false = false := by
  cases legitimatelyEstablished <;> decide

/-- Distinct internal meeting and officer selection rights, alongside own norms. -/
def associationMeetingAndOfficerRights (legitimatelyEstablished : Bool) (withinLawAndStatutes : Bool) : Bool :=
  (legitimatelyEstablished && withinLawAndStatutes)

/-- Sufficient local test: fixing withinLawAndStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationMeetingAndOfficerRights_blocked (legitimatelyEstablished : Bool) :
    associationMeetingAndOfficerRights legitimatelyEstablished false = false := by
  cases legitimatelyEstablished <;> decide

end CanonLaw.BookII.Canon309
