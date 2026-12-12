import Std

namespace CanonLaw.BookII.Canon743

/- Canon 743: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Local route, cleric c.693 separate. -/
def departureIndultGate (definitivelyIncorporated : Bool) (supremeModerator : Bool) (councilConsent : Bool) (reservedToSee : Bool) : Bool :=
  (definitivelyIncorporated && supremeModerator && councilConsent && (!reservedToSee))

/-- Sufficient local test: fixing reservedToSee = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem departureIndultGate_blocked (definitivelyIncorporated : Bool) (supremeModerator : Bool) (councilConsent : Bool) :
    departureIndultGate definitivelyIncorporated supremeModerator councilConsent true = false := by
  cases definitivelyIncorporated <;> cases supremeModerator <;> cases councilConsent <;> decide

/-- Incorporation rights and obligations cease; c.693 preserved. -/
def societyIncorporationRightsEnd (validDepartureIndult : Bool) : Bool :=
  validDepartureIndult

end CanonLaw.BookII.Canon743
