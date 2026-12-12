import Std

namespace CanonLaw.BookVII.Canon1500

/- Canon 1500: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Apply civil law of object location for nature and force. -/
def possessoryCivilLawReception (possessoryAction : Bool) : Bool :=
  possessoryAction

/-- Nature and force of action governed by object location's civil law. -/
def possessorySitusLawDuty (possessoryAction : Bool) (localSitusLaw : Bool) : Bool :=
  (possessoryAction && localSitusLaw)

/-- Sufficient local test: fixing localSitusLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem possessorySitusLawDuty_blocked (possessoryAction : Bool) :
    possessorySitusLawDuty possessoryAction false = false := by
  cases possessoryAction <;> decide

end CanonLaw.BookVII.Canon1500
