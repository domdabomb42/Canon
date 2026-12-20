import Std

namespace CanonLaw.BookVII.Canon1507

/- Canon 1507: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: no citation needed; notary records appearance. -/
def appearanceCitationException (partiesActuallyAppearToPursueCase : Bool) : Bool :=
  partiesActuallyAppearToPursueCase

/-- p1: Judge or president must cite other parties for joinder, subject to §3. -/
def citationDecreeDuty (libellusAcceptedByDecree : Bool) (partiesActuallyAppear : Bool) : Bool :=
  (libellusAcceptedByDecree && (!partiesActuallyAppear))

/- Sufficient local test: fixing partiesActuallyAppear = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationDecreeDuty_blocked (libellusAcceptedByDecree : Bool) :
    citationDecreeDuty libellusAcceptedByDecree true = false := by
  cases libellusAcceptedByDecree <;> decide

/-- p1: Determine written response versus appearance for joinder. -/
def writtenOrAppearanceChoiceDuty (citationDecreeIssued writtenResponseSelected
    appearsToSettleDoubts : Bool) : Bool :=
  citationDecreeIssued && (writtenResponseSelected != appearsToSettleDoubts)

theorem writtenOrAppearanceChoiceDuty_requires_selected_method
    (writtenResponseSelected appearsToSettleDoubts : Bool)
    (h : writtenOrAppearanceChoiceDuty true writtenResponseSelected appearsToSettleDoubts = true) :
    writtenResponseSelected != appearsToSettleDoubts := by
  simpa [writtenOrAppearanceChoiceDuty] using h

/-- p1: Judge may order meeting by new decree. -/
def furtherAppearanceDecreePermission (writtenResponses : Bool) (judgeFindsMeetingNecessary : Bool) : Bool :=
  (writtenResponses && judgeFindsMeetingNecessary)

/- Sufficient local test: fixing judgeFindsMeetingNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem furtherAppearanceDecreePermission_blocked (writtenResponses : Bool) :
    furtherAppearanceDecreePermission writtenResponses false = false := by
  cases writtenResponses <;> decide

/-- p2: Timeliness of citation decree following deemed acceptance, measured from 1506 request, not acceptance date. -/
def deemedAcceptanceCitationDeadline (deemedAccepted : Bool) (daysAfterRequest : Nat) : Bool :=
  (deemedAccepted && (decide (daysAfterRequest ≤ 20)))

/-- Notary records actual appearance despite no citation. -/
def appearanceRecordDuty (partiesActuallyAppearToPursueCase actuaryRecordsAppearance : Bool) : Bool :=
  !partiesActuallyAppearToPursueCase || actuaryRecordsAppearance

theorem appearanceRequiresNotarialRecord
    (actuaryRecordsAppearance : Bool)
    (h : appearanceRecordDuty true actuaryRecordsAppearance = true) :
    actuaryRecordsAppearance = true := by
  simpa [appearanceRecordDuty] using h

end CanonLaw.BookVII.Canon1507
