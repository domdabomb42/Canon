import Std

namespace CanonLaw.BookVII.Canon1632

/- Canon 1632: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: presume ordinary appellate forum under 1438–1439. -/
def defaultAppealForum (appealDestinationUnspecified : Bool) : Bool :=
  appealDestinationUnspecified

/-- p2: Higher appellate tribunal handles matter, subject to prevention under 1415. -/
def higherAppealForumPriority (otherPartyAppealedDifferentTribunal : Bool) (higherGrade : Bool) (subjectTo1415 : Bool) : Bool :=
  (otherPartyAppealedDifferentTribunal && higherGrade && (!subjectTo1415))

/-- Sufficient local test: fixing subjectTo1415 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem higherAppealForumPriority_blocked (otherPartyAppealedDifferentTribunal : Bool) (higherGrade : Bool) :
    higherAppealForumPriority otherPartyAppealedDifferentTribunal higherGrade true = false := by
  cases otherPartyAppealedDifferentTribunal <;> cases higherGrade <;> decide

end CanonLaw.BookVII.Canon1632
