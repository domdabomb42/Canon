import Std

namespace CanonLaw.BookII.Canon442

/- Canon 442: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: consent requirement. -/
def provincialConvocationGate (metropolitan : Bool) (majoritySuffragansConsent : Bool) : Bool :=
  (metropolitan && majoritySuffragansConsent)

/-- Sufficient local test: fixing majoritySuffragansConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provincialConvocationGate_blocked (metropolitan : Bool) :
    provincialConvocationGate metropolitan false = false := by
  cases metropolitan <;> decide

/-- [p1i1] Default competence; c.440 restrictions remain. -/
def provincialCouncilConvocationPower (metropolitan : Bool) (majoritySuffragansConsent : Bool) : Bool :=
  (metropolitan && majoritySuffragansConsent)

/-- Sufficient local test: fixing majoritySuffragansConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provincialCouncilConvocationPower_blocked (metropolitan : Bool) :
    provincialCouncilConvocationPower metropolitan false = false := by
  cases metropolitan <;> decide

/-- [p1i2] Venue within province. -/
def provincialCouncilVenuePower (metropolitan : Bool) (majoritySuffragansConsent : Bool) (venueWithinProvince : Bool) : Bool :=
  (metropolitan && majoritySuffragansConsent && venueWithinProvince)

/-- Sufficient local test: fixing venueWithinProvince = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provincialCouncilVenuePower_blocked (metropolitan : Bool) (majoritySuffragansConsent : Bool) :
    provincialCouncilVenuePower metropolitan majoritySuffragansConsent false = false := by
  cases metropolitan <;> cases majoritySuffragansConsent <;> decide

/-- [p1i3] Agenda and lifecycle decisions. -/
def provincialCouncilAgendaPower (metropolitan : Bool) (majoritySuffragansConsent : Bool) : Bool :=
  (metropolitan && majoritySuffragansConsent)

/-- Sufficient local test: fixing majoritySuffragansConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provincialCouncilAgendaPower_blocked (metropolitan : Bool) :
    provincialCouncilAgendaPower metropolitan false = false := by
  cases metropolitan <;> decide

/-- [p2] Alternative elected suffragan if legitimately impeded. -/
def provincialCouncilPresidingRoute (metropolitan : Bool) (metropolitanImpeded : Bool) (suffraganElected : Bool) : Bool :=
  ((metropolitan && (!metropolitanImpeded)) || (metropolitanImpeded && suffraganElected))

/-- Sufficient local test: fixing metropolitanImpeded = true, suffraganElected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provincialCouncilPresidingRoute_blocked (metropolitan : Bool) :
    provincialCouncilPresidingRoute metropolitan true false = false := by
  cases metropolitan <;> decide

/-- Sufficient local test: fixing metropolitanImpeded = true, suffraganElected = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provincialCouncilPresidingRoute_sufficient (metropolitan : Bool) :
    provincialCouncilPresidingRoute metropolitan true true = true := by
  cases metropolitan <;> decide

end CanonLaw.BookII.Canon442
