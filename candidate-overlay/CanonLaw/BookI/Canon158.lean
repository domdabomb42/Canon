import Std

namespace CanonLaw.BookI.Canon158

/- Canon 158: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: timing gate; competent recipient and presentation right separate. -/
def presentationDeadlineGate (alternativeLawfulDeadline : Bool) (withinAlternative : Bool) (monthsFromNotice : Nat) : Bool :=
  (((!alternativeLawfulDeadline) && (decide (monthsFromNotice ≤ 3))) || (alternativeLawfulDeadline && withinAlternative))

/-- §1: presentation directed to installing authority; deadline separate. -/
def presentationRecipientDuty (presentationRight : Bool) (competentInstallationAuthority : Bool) : Bool :=
  (presentationRight && competentInstallationAuthority)

/-- Sufficient local test: fixing competentInstallationAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presentationRecipientDuty_blocked (presentationRight : Bool) :
    presentationRecipientDuty presentationRight false = false := by
  cases presentationRight <;> decide

/-- §2: designate proposed person under cc.165–179. -/
def groupDesignationRegime (groupHasPresentationRight : Bool) : Bool :=
  groupHasPresentationRight

end CanonLaw.BookI.Canon158
