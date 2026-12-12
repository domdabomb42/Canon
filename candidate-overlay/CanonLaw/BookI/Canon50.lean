import Std

namespace CanonLaw.BookI.Canon50

/- Canon 50: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Pre-decree procedural obligation, not general validity criterion. -/
def procedureSatisfied (necessaryEvidenceSought : Bool) (affectedRights : Bool) (hearingPossible : Bool) (heard : Bool) : Bool :=
  (necessaryEvidenceSought && ((!affectedRights) || (!hearingPossible) || heard))

/-- Sufficient local test: fixing necessaryEvidenceSought = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem procedureSatisfied_blocked (affectedRights : Bool) (hearingPossible : Bool) (heard : Bool) :
    procedureSatisfied false affectedRights hearingPossible heard = false := by
  cases affectedRights <;> cases hearingPossible <;> cases heard <;> decide

/-- Sufficient local test: fixing necessaryEvidenceSought = true, heard = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem procedureSatisfied_sufficient (affectedRights : Bool) (hearingPossible : Bool) :
    procedureSatisfied true affectedRights hearingPossible true = true := by
  cases affectedRights <;> cases hearingPossible <;> decide

end CanonLaw.BookI.Canon50
