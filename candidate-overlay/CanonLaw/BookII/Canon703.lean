import Std

namespace CanonLaw.BookII.Canon703

/- Canon 703: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Expulsion from house distinct from dismissal from institute. -/
def immediateExpulsionGate (graveExternalScandal : Bool) (mostGraveImminentHarm : Bool) (majorSuperior : Bool) (dangerInDelay : Bool) (localSuperior : Bool) (councilConsent : Bool) : Bool :=
  ((graveExternalScandal || mostGraveImminentHarm) && (majorSuperior || (dangerInDelay && localSuperior && councilConsent)))

/-- Sufficient local test: fixing majorSuperior = false, councilConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem immediateExpulsionGate_blocked (graveExternalScandal : Bool) (mostGraveImminentHarm : Bool) (dangerInDelay : Bool) (localSuperior : Bool) :
    immediateExpulsionGate graveExternalScandal mostGraveImminentHarm false dangerInDelay localSuperior false = false := by
  cases graveExternalScandal <;> cases mostGraveImminentHarm <;> cases dangerInDelay <;> cases localSuperior <;> decide

/-- Sufficient local test: fixing mostGraveImminentHarm = true, majorSuperior = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem immediateExpulsionGate_sufficient (graveExternalScandal : Bool) (dangerInDelay : Bool) (localSuperior : Bool) (councilConsent : Bool) :
    immediateExpulsionGate graveExternalScandal true true dangerInDelay localSuperior councilConsent = true := by
  cases graveExternalScandal <;> cases dangerInDelay <;> cases localSuperior <;> cases councilConsent <;> decide

/-- Begin lawful dismissal process or refer case to Apostolic See when necessary; not automatic dismissal. -/
def expulsionFollowupDuty (immediateExpulsion : Bool) (followupNecessary : Bool) : Bool :=
  (immediateExpulsion && followupNecessary)

/-- Sufficient local test: fixing followupNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expulsionFollowupDuty_blocked (immediateExpulsion : Bool) :
    expulsionFollowupDuty immediateExpulsion false = false := by
  cases immediateExpulsion <;> decide

end CanonLaw.BookII.Canon703
