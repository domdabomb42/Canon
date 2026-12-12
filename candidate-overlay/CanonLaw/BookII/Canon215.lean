import Std

namespace CanonLaw.BookII.Canon215

/- Canon 215: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Right to associations and meetings for specified purposes; general restrictions remain. -/
def associationLibertyGate (faithful : Bool) (qualifyingPurpose : Bool) : Bool :=
  (faithful && qualifyingPurpose)

/-- Sufficient local test: fixing qualifyingPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationLibertyGate_blocked (faithful : Bool) :
    associationLibertyGate faithful false = false := by
  cases faithful <;> decide

/-- [main] Freedom of assembly for eligible purposes. -/
def qualifyingMeetingRight (faithful : Bool) (qualifyingCommonPurpose : Bool) : Bool :=
  (faithful && qualifyingCommonPurpose)

/-- Sufficient local test: fixing qualifyingCommonPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem qualifyingMeetingRight_blocked (faithful : Bool) :
    qualifyingMeetingRight faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookII.Canon215
