import Std

namespace CanonLaw.BookII.Canon507

/- Canon 507: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: auxiliary offices not restricted to members. -/
def nonmemberOfficeGate (cleric : Bool) (notChapterMember : Bool) (statutoryOffice : Bool) : Bool :=
  (cleric && notChapterMember && statutoryOffice)

/-- Sufficient local test: fixing statutoryOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonmemberOfficeGate_blocked (cleric : Bool) (notChapterMember : Bool) :
    nonmemberOfficeGate cleric notChapterMember false = false := by
  cases cleric <;> cases notChapterMember <;> decide

/-- [p1] Provide presiding canon and statutory offices. -/
def chapterPresiderOfficeDuty (chapter : Bool) : Bool :=
  chapter

end CanonLaw.BookII.Canon507
