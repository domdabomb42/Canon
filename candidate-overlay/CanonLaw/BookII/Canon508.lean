import Std

namespace CanonLaw.BookII.Canon508

/- Canon 508: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary nondelegable faculty; other faculties separate. -/
def penitentiaryAbsolutionGate (canonPenitentiary : Bool) (sacramentalForum : Bool) (undeclaredAutomaticCensure : Bool) (reservedToSee : Bool) (personInDiocese : Bool) (diocesanMember : Bool) : Bool :=
  (canonPenitentiary && sacramentalForum && undeclaredAutomaticCensure && (!reservedToSee) && (personInDiocese || diocesanMember))

/-- Sufficient local test: fixing reservedToSee = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penitentiaryAbsolutionGate_blocked (canonPenitentiary : Bool) (sacramentalForum : Bool) (undeclaredAutomaticCensure : Bool) (personInDiocese : Bool) (diocesanMember : Bool) :
    penitentiaryAbsolutionGate canonPenitentiary sacramentalForum undeclaredAutomaticCensure true personInDiocese diocesanMember = false := by
  cases canonPenitentiary <;> cases sacramentalForum <;> cases undeclaredAutomaticCensure <;> cases personInDiocese <;> cases diocesanMember <;> decide

/-- [p2] Appoint priest for same function where no chapter. -/
def noChapterPenitentiaryAppointmentDuty (diocesanBishop : Bool) (noChapter : Bool) : Bool :=
  (diocesanBishop && noChapter)

/-- Sufficient local test: fixing noChapter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem noChapterPenitentiaryAppointmentDuty_blocked (diocesanBishop : Bool) :
    noChapterPenitentiaryAppointmentDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon508
