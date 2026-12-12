import Std

namespace CanonLaw.BookVII.Canon1722

/- Canon 1722: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Interim protective measures, not adjudicated penalties. -/
def precautionaryMeasureGate (promoterHeard : Bool) (accusedCited : Bool) (qualifyingProtectivePurpose : Bool) (processPending : Bool) : Bool :=
  (promoterHeard && accusedCited && qualifyingProtectivePurpose && processPending)

/-- Sufficient local test: fixing processPending = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem precautionaryMeasureGate_blocked (promoterHeard : Bool) (accusedCited : Bool) (qualifyingProtectivePurpose : Bool) :
    precautionaryMeasureGate promoterHeard accusedCited qualifyingProtectivePurpose false = false := by
  cases promoterHeard <;> cases accusedCited <;> cases qualifyingProtectivePurpose <;> decide

/-- Revocation duty or automatic ending, respectively. -/
def precautionaryMeasureEnd (causeCeased : Bool) (processCeased : Bool) : Bool :=
  (causeCeased || processCeased)

/-- Sufficient local test: fixing processCeased = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem precautionaryMeasureEnd_sufficient (causeCeased : Bool) :
    precautionaryMeasureEnd causeCeased true = true := by
  cases causeCeased <;> decide

end CanonLaw.BookVII.Canon1722
