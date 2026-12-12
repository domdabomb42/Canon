import Std

namespace CanonLaw.BookII.Canon348

/- Canon 348: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: session-limited office. -/
def specialSecretaryTermEnds (specialSecretary : Bool) (sessionCompleted : Bool) : Bool :=
  (specialSecretary && sessionCompleted)

/-- Sufficient local test: fixing sessionCompleted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialSecretaryTermEnds_blocked (specialSecretary : Bool) :
    specialSecretaryTermEnds specialSecretary false = false := by
  cases specialSecretary <;> decide

/-- [p1] End of council members' functions; not general secretary's own office. -/
def secretariatCouncilTermEnds (newGeneralSessionBegins : Bool) : Bool :=
  newGeneralSessionBegins

end CanonLaw.BookII.Canon348
