import Std

namespace CanonLaw.BookVII.Canon1434

/- Canon 1434: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 2: request has same procedural force. -/
def officialRequestEquivalence (participatingPromoterOrDefender : Bool) (requestRequired : Bool) (noExpressException : Bool) : Bool :=
  (participatingPromoterOrDefender && requestRequired && noExpressException)

/-- Sufficient local test: fixing noExpressException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officialRequestEquivalence_blocked (participatingPromoterOrDefender : Bool) (requestRequired : Bool) :
    officialRequestEquivalence participatingPromoterOrDefender requestRequired false = false := by
  cases participatingPromoterOrDefender <;> cases requestRequired <;> decide

/-- Hear participating promoter and defender if law requires hearing parties. -/
def officialHearingDuty (partyHearingRequired : Bool) (officialParticipates : Bool) (expressException : Bool) : Bool :=
  (partyHearingRequired && officialParticipates && (!expressException))

/-- Sufficient local test: fixing expressException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officialHearingDuty_blocked (partyHearingRequired : Bool) (officialParticipates : Bool) :
    officialHearingDuty partyHearingRequired officialParticipates true = false := by
  cases partyHearingRequired <;> cases officialParticipates <;> decide

end CanonLaw.BookVII.Canon1434
