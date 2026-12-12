import Std

namespace CanonLaw.BookIII.Canon831

/- Canon 831: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: additional permission for clerics/religious. -/
def hostilePeriodicalWritingGate (faithful : Bool) (justReasonableCause : Bool) (clericOrReligious : Bool) (localOrdinaryPermission : Bool) : Bool :=
  (faithful && justReasonableCause && ((!clericOrReligious) || localOrdinaryPermission))

/-- Sufficient local test: fixing justReasonableCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem hostilePeriodicalWritingGate_blocked (faithful : Bool) (clericOrReligious : Bool) (localOrdinaryPermission : Bool) :
    hostilePeriodicalWritingGate faithful false clericOrReligious localOrdinaryPermission = false := by
  cases faithful <;> cases clericOrReligious <;> cases localOrdinaryPermission <;> decide

/-- Sufficient local test: fixing faithful = true, justReasonableCause = true, localOrdinaryPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem hostilePeriodicalWritingGate_sufficient (clericOrReligious : Bool) :
    hostilePeriodicalWritingGate true true clericOrReligious true = true := by
  cases clericOrReligious <;> decide

/-- [p2] Set norms for clerics and religious discussing Catholic teaching or morals on radio/TV. -/
def broadcastRequirementsNormCompetence (conference : Bool) : Bool :=
  conference

end CanonLaw.BookIII.Canon831
