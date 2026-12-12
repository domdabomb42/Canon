import Std

namespace CanonLaw.BookI.Canon36

/- Canon 36: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: strict interpretation in specified doubtful cases. -/
def strictInDoubt (doubt : Bool) (litigation : Bool) (penalThreatOrImposition : Bool) (restrictsPersonalRights : Bool) (harmsAcquiredRights : Bool) (contraryPrivateBenefit : Bool) : Bool :=
  (doubt && (litigation || penalThreatOrImposition || restrictsPersonalRights || harmsAcquiredRights || contraryPrivateBenefit))

/-- Sufficient local test: fixing doubt = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem strictInDoubt_blocked (litigation : Bool) (penalThreatOrImposition : Bool) (restrictsPersonalRights : Bool) (harmsAcquiredRights : Bool) (contraryPrivateBenefit : Bool) :
    strictInDoubt false litigation penalThreatOrImposition restrictsPersonalRights harmsAcquiredRights contraryPrivateBenefit = false := by
  cases litigation <;> cases penalThreatOrImposition <;> cases restrictsPersonalRights <;> cases harmsAcquiredRights <;> cases contraryPrivateBenefit <;> decide

/-- Sufficient local test: fixing doubt = true, contraryPrivateBenefit = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem strictInDoubt_sufficient (litigation : Bool) (penalThreatOrImposition : Bool) (restrictsPersonalRights : Bool) (harmsAcquiredRights : Bool) :
    strictInDoubt true litigation penalThreatOrImposition restrictsPersonalRights harmsAcquiredRights true = true := by
  cases litigation <;> cases penalThreatOrImposition <;> cases restrictsPersonalRights <;> cases harmsAcquiredRights <;> decide

/-- §1: remaining doubtful cases broad; ordinary meaning remains baseline. -/
def broadInDoubt (doubt : Bool) (litigation : Bool) (penalThreatOrImposition : Bool) (restrictsPersonalRights : Bool) (harmsAcquiredRights : Bool) (contraryPrivateBenefit : Bool) : Bool :=
  (doubt && (!(litigation || penalThreatOrImposition || restrictsPersonalRights || harmsAcquiredRights || contraryPrivateBenefit)))

/-- Sufficient local test: fixing contraryPrivateBenefit = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem broadInDoubt_blocked (doubt : Bool) (litigation : Bool) (penalThreatOrImposition : Bool) (restrictsPersonalRights : Bool) (harmsAcquiredRights : Bool) :
    broadInDoubt doubt litigation penalThreatOrImposition restrictsPersonalRights harmsAcquiredRights true = false := by
  cases doubt <;> cases litigation <;> cases penalThreatOrImposition <;> cases restrictsPersonalRights <;> cases harmsAcquiredRights <;> decide

/-- §2: no extension beyond expressed cases. -/
def extensionForbidden (outsideExpressCases : Bool) : Bool :=
  outsideExpressCases

/-- §1: ordinary wording and common speech are the baseline before doubt. -/
def ordinaryMeaningRequired (administrativeAct : Bool) : Bool :=
  administrativeAct

end CanonLaw.BookI.Canon36
