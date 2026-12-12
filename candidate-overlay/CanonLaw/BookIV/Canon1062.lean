import Std

namespace CanonLaw.BookIV.Canon1062

/- Canon 1062: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: damages action possible, no action compelling marriage. -/
def damagesActionGate (promiseToMarry : Bool) (damagesWarranted : Bool) : Bool :=
  (promiseToMarry && damagesWarranted)

/-- Sufficient local test: fixing damagesWarranted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem damagesActionGate_blocked (promiseToMarry : Bool) :
    damagesActionGate promiseToMarry false = false := by
  cases promiseToMarry <;> decide

/-- p1: Engagement governed by conference particular law with customs and civil law considered. -/
def engagementParticularLawScope (unilateralPromise : Bool) (bilateralPromise : Bool) : Bool :=
  (unilateralPromise || bilateralPromise)

/-- Sufficient local test: fixing bilateralPromise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem engagementParticularLawScope_sufficient (unilateralPromise : Bool) :
    engagementParticularLawScope unilateralPromise true = true := by
  cases unilateralPromise <;> decide

/-- p1: Conference must consider local custom and civil law. -/
def engagementLegislatorConsiderationDuty (conferenceEstablishesEngagementLaw : Bool) : Bool :=
  conferenceEstablishesEngagementLaw

/-- No action to compel marriage based on promise. -/
def engagementCompulsionActionBar (actionToCompelMarriageBasedOnPromise : Bool) : Bool :=
  actionToCompelMarriageBasedOnPromise

end CanonLaw.BookIV.Canon1062
