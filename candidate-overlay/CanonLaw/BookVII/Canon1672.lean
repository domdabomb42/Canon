import Std

namespace CanonLaw.BookVII.Canon1672

/- Canon 1672: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2015 replacement: alternate territorial heads of competence. -/
def territorialForum (reservedToSee : Bool) (celebrationPlace : Bool) (partyDomicileOrQuasi : Bool) (majorityProofsPlace : Bool) : Bool :=
  ((!reservedToSee) && (celebrationPlace || partyDomicileOrQuasi || majorityProofsPlace))

/-- Sufficient local test: fixing reservedToSee = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem territorialForum_blocked (celebrationPlace : Bool) (partyDomicileOrQuasi : Bool) (majorityProofsPlace : Bool) :
    territorialForum true celebrationPlace partyDomicileOrQuasi majorityProofsPlace = false := by
  cases celebrationPlace <;> cases partyDomicileOrQuasi <;> cases majorityProofsPlace <;> decide

/-- Sufficient local test: fixing reservedToSee = false, majorityProofsPlace = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem territorialForum_sufficient (celebrationPlace : Bool) (partyDomicileOrQuasi : Bool) :
    territorialForum false celebrationPlace partyDomicileOrQuasi true = true := by
  cases celebrationPlace <;> cases partyDomicileOrQuasi <;> decide

/-- maini1: Revised territorial title. -/
def marriageCelebrationForum (notReserved : Bool) (celebrationPlace : Bool) : Bool :=
  (notReserved && celebrationPlace)

/-- Sufficient local test: fixing celebrationPlace = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageCelebrationForum_blocked (notReserved : Bool) :
    marriageCelebrationForum notReserved false = false := by
  cases notReserved <;> decide

/-- maini2: No old respondent consent requirement added. -/
def eitherPartyResidenceForum (notReserved : Bool) (eitherDomicileOrQuasiDomicile : Bool) : Bool :=
  (notReserved && eitherDomicileOrQuasiDomicile)

/-- Sufficient local test: fixing eitherDomicileOrQuasiDomicile = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem eitherPartyResidenceForum_blocked (notReserved : Bool) :
    eitherPartyResidenceForum notReserved false = false := by
  cases notReserved <;> decide

/-- maini3: Revised proof-location title. -/
def majorityEvidenceForum (notReserved : Bool) (mostProofsCollectedThere : Bool) : Bool :=
  (notReserved && mostProofsCollectedThere)

/-- Sufficient local test: fixing mostProofsCollectedThere = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem majorityEvidenceForum_blocked (notReserved : Bool) :
    majorityEvidenceForum notReserved false = false := by
  cases notReserved <;> decide

end CanonLaw.BookVII.Canon1672
