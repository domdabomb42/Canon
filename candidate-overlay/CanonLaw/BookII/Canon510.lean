import Std

namespace CanonLaw.BookII.Canon510

/- Canon 510: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: rebuttable presumption. -/
def almsPresumedForParish (parochialAndCapitularChurch : Bool) (alms : Bool) (contraryEvidence : Bool) : Bool :=
  (parochialAndCapitularChurch && alms && (!contraryEvidence))

/-- Sufficient local test: fixing contraryEvidence = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem almsPresumedForParish_blocked (parochialAndCapitularChurch : Bool) (alms : Bool) :
    almsPresumedForParish parochialAndCapitularChurch alms true = false := by
  cases parochialAndCapitularChurch <;> cases alms <;> decide

/-- [p1] No new unions; bishop separates existing ones. -/
def newChapterParishUnionBar (newParishUnionWithChapter : Bool) : Bool :=
  newParishUnionWithChapter

/-- [p2] Pastor required, may be nonmember; ordinary pastoral rights and duties. -/
def dualChurchPastorAppointmentDuty (churchBothParochialAndCapitular : Bool) : Bool :=
  churchBothParochialAndCapitular

/-- [p3] Set coordination rules and resolve conflicts prioritizing pastoral needs. -/
def dualChurchConflictResolutionDuty (diocesanBishop : Bool) (parochialCapitularConflict : Bool) : Bool :=
  (diocesanBishop && parochialCapitularConflict)

/-- Sufficient local test: fixing parochialCapitularConflict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dualChurchConflictResolutionDuty_blocked (diocesanBishop : Bool) :
    dualChurchConflictResolutionDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon510
