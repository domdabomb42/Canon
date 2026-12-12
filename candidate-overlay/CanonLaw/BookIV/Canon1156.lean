import Std

namespace CanonLaw.BookIV.Canon1156

/- Canon 1156: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: required consent renewal after impediment removed. -/
def simpleConvalidationGate (dirimentImpedimentCeasedOrDispensed : Bool) (atLeastAwarePartyRenewsConsent : Bool) : Bool :=
  (dirimentImpedimentCeasedOrDispensed && atLeastAwarePartyRenewsConsent)

/-- Sufficient local test: fixing atLeastAwarePartyRenewsConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem simpleConvalidationGate_blocked (dirimentImpedimentCeasedOrDispensed : Bool) :
    simpleConvalidationGate dirimentImpedimentCeasedOrDispensed false = false := by
  cases dirimentImpedimentCeasedOrDispensed <;> decide

/-- p2: Renewal even where original consent persists; distinguish sanation. -/
def simpleConvalidationRenewalRequired (convalidationForImpediment : Bool) : Bool :=
  convalidationForImpediment

end CanonLaw.BookIV.Canon1156
