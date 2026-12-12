import Std

namespace CanonLaw.BookI.Canon193

/- Canon 193: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1–2: narrow local gate; exception624 only where applicable. -/
def protectedRemovalGate (indefiniteOrUnexpiredTerm : Bool) (graveCause : Bool) (prescribedProcedure : Bool) (exception624 : Bool) : Bool :=
  (indefiniteOrUnexpiredTerm && (!exception624) && graveCause && prescribedProcedure)

/-- Sufficient local test: fixing exception624 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem protectedRemovalGate_blocked (indefiniteOrUnexpiredTerm : Bool) (graveCause : Bool) (prescribedProcedure : Bool) :
    protectedRemovalGate indefiniteOrUnexpiredTerm graveCause prescribedProcedure true = false := by
  cases indefiniteOrUnexpiredTerm <;> cases graveCause <;> cases prescribedProcedure <;> decide

/-- §4: writing required for effect of decree. -/
def effectiveDecree (writtenCommunication : Bool) : Bool :=
  writtenCommunication

/-- §3: discretionary office removal for just cause, distinct from protected offices. -/
def discretionaryRemovalGate (officeAtPrudentDiscretion : Bool) (competentAuthorityJudgment : Bool) (justCause : Bool) : Bool :=
  (officeAtPrudentDiscretion && competentAuthorityJudgment && justCause)

/-- Sufficient local test: fixing justCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem discretionaryRemovalGate_blocked (officeAtPrudentDiscretion : Bool) (competentAuthorityJudgment : Bool) :
    discretionaryRemovalGate officeAtPrudentDiscretion competentAuthorityJudgment false = false := by
  cases officeAtPrudentDiscretion <;> cases competentAuthorityJudgment <;> decide

end CanonLaw.BookI.Canon193
