import Std

namespace CanonLaw.BookII.Canon299

/- Canon 299: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: review of statutes required for recognition; juridic personality separate. -/
def privateAssociationRecognitionGate (competentAuthorityReviewedStatutes : Bool) : Bool :=
  competentAuthorityReviewedStatutes

/-- [p1] Reserved purposes under c.301 excluded. -/
def privateFoundingFreedom (faithful : Bool) (privateAgreement : Bool) (eligiblePurpose : Bool) (reservedPurpose : Bool) : Bool :=
  (faithful && privateAgreement && eligiblePurpose && (!reservedPurpose))

/-- Sufficient local test: fixing reservedPurpose = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateFoundingFreedom_blocked (faithful : Bool) (privateAgreement : Bool) (eligiblePurpose : Bool) :
    privateFoundingFreedom faithful privateAgreement eligiblePurpose true = false := by
  cases faithful <;> cases privateAgreement <;> cases eligiblePurpose <;> decide

/-- [p2] Praise does not convert to public association. -/
def privateClassificationDespitePraise (privatelyFounded : Bool) (praisedOrCommended : Bool) : Bool :=
  (privatelyFounded && praisedOrCommended)

/-- Sufficient local test: fixing praisedOrCommended = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateClassificationDespitePraise_blocked (privatelyFounded : Bool) :
    privateClassificationDespitePraise privatelyFounded false = false := by
  cases privatelyFounded <;> decide

end CanonLaw.BookII.Canon299
