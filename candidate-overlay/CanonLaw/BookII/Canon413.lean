import Std

namespace CanonLaw.BookII.Canon413

/- Canon 413: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: fallback to consultors. -/
def consultorsChoosePriest (seeImpeded : Bool) (coadjutorAvailable : Bool) (listAvailable : Bool) : Bool :=
  (seeImpeded && (!coadjutorAvailable) && (!listAvailable))

/-- Sufficient local test: fixing listAvailable = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consultorsChoosePriest_blocked (seeImpeded : Bool) (coadjutorAvailable : Bool) :
    consultorsChoosePriest seeImpeded coadjutorAvailable true = false := by
  cases seeImpeded <;> cases coadjutorAvailable <;> decide

/-- [p1] First priority, subject to Holy See provision. -/
def impededCoadjutorGovernance (seeImpeded : Bool) (availableCoadjutor : Bool) (holySeeOtherwise : Bool) : Bool :=
  (seeImpeded && availableCoadjutor && (!holySeeOtherwise))

/-- Sufficient local test: fixing holySeeOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem impededCoadjutorGovernance_blocked (seeImpeded : Bool) (availableCoadjutor : Bool) :
    impededCoadjutorGovernance seeImpeded availableCoadjutor true = false := by
  cases seeImpeded <;> cases availableCoadjutor <;> decide

/-- [p1] Priority list route distinct from consultor selection. -/
def impededListSuccessorGate (seeImpeded : Bool) (noAvailableCoadjutor : Bool) (listAvailable : Bool) (nextEligibleUnderList : Bool) (holySeeOtherwise : Bool) : Bool :=
  (seeImpeded && noAvailableCoadjutor && listAvailable && nextEligibleUnderList && (!holySeeOtherwise))

/-- Sufficient local test: fixing holySeeOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem impededListSuccessorGate_blocked (seeImpeded : Bool) (noAvailableCoadjutor : Bool) (listAvailable : Bool) (nextEligibleUnderList : Bool) :
    impededListSuccessorGate seeImpeded noAvailableCoadjutor listAvailable nextEligibleUnderList true = false := by
  cases seeImpeded <;> cases noAvailableCoadjutor <;> cases listAvailable <;> cases nextEligibleUnderList <;> decide

/-- [p1] List renewed at least every three years; secrecy and metropolitan communication separately required. -/
def impededListRenewalDuty (diocesanBishop : Bool) (yearsSinceRenewal : Nat) : Bool :=
  (diocesanBishop && (decide (yearsSinceRenewal ≥ 3)))

/-- [p3] Advise Holy See promptly of office and impediment. -/
def impededSeeNoticeDuty (assumedGovernanceUnder413 : Bool) : Bool :=
  assumedGovernanceUnder413

end CanonLaw.BookII.Canon413
