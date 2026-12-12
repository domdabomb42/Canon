import Std

namespace CanonLaw.BookII.Canon441

/- Canon 441: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 3: presidential selection. -/
def plenaryPresidentSelectionGate (conferenceChooses : Bool) (diocesanBishop : Bool) (apostolicApproval : Bool) : Bool :=
  (conferenceChooses && diocesanBishop && apostolicApproval)

/-- Sufficient local test: fixing apostolicApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem plenaryPresidentSelectionGate_blocked (conferenceChooses : Bool) (diocesanBishop : Bool) :
    plenaryPresidentSelectionGate conferenceChooses diocesanBishop false = false := by
  cases conferenceChooses <;> cases diocesanBishop <;> decide

/-- [maini1] Conference convokes plenary council. -/
def plenaryCouncilConvocationCompetence (conference : Bool) (plenaryCouncil : Bool) : Bool :=
  (conference && plenaryCouncil)

/-- Sufficient local test: fixing plenaryCouncil = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem plenaryCouncilConvocationCompetence_blocked (conference : Bool) :
    plenaryCouncilConvocationCompetence conference false = false := by
  cases conference <;> decide

/-- [maini2] Conference selects venue within territory. -/
def plenaryCouncilVenueGate (conference : Bool) (venueWithinTerritory : Bool) : Bool :=
  (conference && venueWithinTerritory)

/-- Sufficient local test: fixing venueWithinTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem plenaryCouncilVenueGate_blocked (conference : Bool) :
    plenaryCouncilVenueGate conference false = false := by
  cases conference <;> decide

/-- [maini4] Set agenda, dates and duration; postpone, extend and conclude. -/
def plenaryCouncilAgendaCompetence (conference : Bool) (plenaryCouncil : Bool) : Bool :=
  (conference && plenaryCouncil)

/-- Sufficient local test: fixing plenaryCouncil = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem plenaryCouncilAgendaCompetence_blocked (conference : Bool) :
    plenaryCouncilAgendaCompetence conference false = false := by
  cases conference <;> decide

end CanonLaw.BookII.Canon441
