import Std

namespace CanonLaw.BookIV.Canon1077

/- Canon 1077: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: only supreme authority can attach nullifying clause to prohibition. -/
def nullifyingClauseCompetence (supremeAuthority : Bool) : Bool :=
  supremeAuthority

/-- p1: Temporary prohibition power not nullifying clause. -/
def temporaryMarriageProhibitionGate (localOrdinary : Bool) (ownSubjectOrPresent : Bool) (graveCause : Bool) (causeContinues : Bool) (temporary : Bool) : Bool :=
  (localOrdinary && ownSubjectOrPresent && graveCause && causeContinues && temporary)

/-- Sufficient local test: fixing temporary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryMarriageProhibitionGate_blocked (localOrdinary : Bool) (ownSubjectOrPresent : Bool) (graveCause : Bool) (causeContinues : Bool) :
    temporaryMarriageProhibitionGate localOrdinary ownSubjectOrPresent graveCause causeContinues false = false := by
  cases localOrdinary <;> cases ownSubjectOrPresent <;> cases graveCause <;> cases causeContinues <;> decide

end CanonLaw.BookIV.Canon1077
