import Std

namespace CanonLaw.BookI.Canon38

/- Canon 38: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No effect to the extent of harm/contrariety; competent express derogation defeats this barrier only. -/
def lackOfEffect (injuresAcquiredRight : Bool) (contraryLaw : Bool) (contraryApprovedCustom : Bool) (competent : Bool) (expressDerogation : Bool) : Bool :=
  ((injuresAcquiredRight || contraryLaw || contraryApprovedCustom) && (!(competent && expressDerogation)))

/-- Sufficient local test: fixing competent = true, expressDerogation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lackOfEffect_blocked (injuresAcquiredRight : Bool) (contraryLaw : Bool) (contraryApprovedCustom : Bool) :
    lackOfEffect injuresAcquiredRight contraryLaw contraryApprovedCustom true true = false := by
  cases injuresAcquiredRight <;> cases contraryLaw <;> cases contraryApprovedCustom <;> decide

/-- Sufficient local test: fixing contraryApprovedCustom = true, expressDerogation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lackOfEffect_sufficient (injuresAcquiredRight : Bool) (contraryLaw : Bool) (competent : Bool) :
    lackOfEffect injuresAcquiredRight contraryLaw true competent false = true := by
  cases injuresAcquiredRight <;> cases contraryLaw <;> cases competent <;> decide

end CanonLaw.BookI.Canon38
