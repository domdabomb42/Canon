import Std

namespace CanonLaw.BookIV.Canon858

/- Canon 858: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: each parish church has baptismal font, without prejudice to cumulative right. -/
def parishFontDuty (parishChurch : Bool) : Bool :=
  parishChurch

/-- p2: Permission or order for additional font. -/
def additionalFontAuthorizationGate (localOrdinary : Bool) (pastorHeard : Bool) (faithfulConvenience : Bool) : Bool :=
  (localOrdinary && pastorHeard && faithfulConvenience)

/-- Sufficient local test: fixing faithfulConvenience = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalFontAuthorizationGate_blocked (localOrdinary : Bool) (pastorHeard : Bool) :
    additionalFontAuthorizationGate localOrdinary pastorHeard false = false := by
  cases localOrdinary <;> cases pastorHeard <;> decide

/-- Parish font rule preserves acquired cumulative rights of other churches. -/
def otherChurchAcquiredFontRightPreserved (priorCumulativeRight : Bool) : Bool :=
  priorCumulativeRight

end CanonLaw.BookIV.Canon858
