import Std

namespace CanonLaw.BookII.Canon487

/- Canon 487: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary archive access. -/
def archiveAccessGate (bishopPermission : Bool) (moderatorPermission : Bool) (chancellorPermission : Bool) : Bool :=
  (bishopPermission || (moderatorPermission && chancellorPermission))

/-- Sufficient local test: fixing bishopPermission = false, chancellorPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem archiveAccessGate_blocked (moderatorPermission : Bool) :
    archiveAccessGate false moderatorPermission false = false := by
  cases moderatorPermission <;> decide

/-- Sufficient local test: fixing bishopPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem archiveAccessGate_sufficient (moderatorPermission : Bool) (chancellorPermission : Bool) :
    archiveAccessGate true moderatorPermission chancellorPermission = true := by
  cases moderatorPermission <;> cases chancellorPermission <;> decide

/-- [p1] Entry permission route; keys restricted to bishop and chancellor. -/
def ordinaryArchiveEntryRoute (bishopPermission : Bool) (moderatorPermission : Bool) (chancellorPermission : Bool) : Bool :=
  (bishopPermission || (moderatorPermission && chancellorPermission))

/-- Sufficient local test: fixing bishopPermission = false, chancellorPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryArchiveEntryRoute_blocked (moderatorPermission : Bool) :
    ordinaryArchiveEntryRoute false moderatorPermission false = false := by
  cases moderatorPermission <;> decide

/-- Sufficient local test: fixing bishopPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryArchiveEntryRoute_sufficient (moderatorPermission : Bool) (chancellorPermission : Bool) :
    ordinaryArchiveEntryRoute true moderatorPermission chancellorPermission = true := by
  cases moderatorPermission <;> cases chancellorPermission <;> decide

/-- [p2] Right to authentic copy personally or by proxy. -/
def authenticPersonalDocumentCopyRight (interestedPerson : Bool) (publicByNature : Bool) (concernsOwnPersonalStatus : Bool) : Bool :=
  (interestedPerson && publicByNature && concernsOwnPersonalStatus)

/-- Sufficient local test: fixing concernsOwnPersonalStatus = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem authenticPersonalDocumentCopyRight_blocked (interestedPerson : Bool) (publicByNature : Bool) :
    authenticPersonalDocumentCopyRight interestedPerson publicByNature false = false := by
  cases interestedPerson <;> cases publicByNature <;> decide

end CanonLaw.BookII.Canon487
