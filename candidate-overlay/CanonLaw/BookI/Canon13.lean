import Std

namespace CanonLaw.BookI.Canon13

/- Canon 13: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: presumption, not fact of territoriality. -/
def presumeTerritorial (contraryEvidence : Bool) : Bool :=
  (!contraryEvidence)

/-- §2 n.1: exception to home particular-law exemption while absent; other scope gates supplied. -/
def travelerHomeBinding (homePersonal : Bool) (harmAtHome : Bool) : Bool :=
  (homePersonal || harmAtHome)

/-- Sufficient local test: fixing harmAtHome = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem travelerHomeBinding_sufficient (homePersonal : Bool) :
    travelerHomeBinding homePersonal true = true := by
  cases homePersonal <;> decide

/-- §2 n.2: exceptions to host particular-law exemption. -/
def travelerHostBinding (publicOrder : Bool) (actFormalities : Bool) (immovableHere : Bool) : Bool :=
  (publicOrder || actFormalities || immovableHere)

/-- Sufficient local test: fixing immovableHere = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem travelerHostBinding_sufficient (publicOrder : Bool) (actFormalities : Bool) :
    travelerHostBinding publicOrder actFormalities true = true := by
  cases publicOrder <;> cases actFormalities <;> decide

/-- §3: applicable laws at actual location, subject to other personal scope requirements. -/
def transientBinding (inForceHere : Bool) : Bool :=
  inForceHere

/-- §2 n.1: express negative obligation judgment on this ground only. -/
def homeTravelExemption (traveler : Bool) (absentHome : Bool) (lawParticular : Bool) (homePersonal : Bool) (harmAtHome : Bool) : Bool :=
  (traveler && absentHome && lawParticular && (!(homePersonal || harmAtHome)))

/-- Sufficient local test: fixing harmAtHome = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem homeTravelExemption_blocked (traveler : Bool) (absentHome : Bool) (lawParticular : Bool) (homePersonal : Bool) :
    homeTravelExemption traveler absentHome lawParticular homePersonal true = false := by
  cases traveler <;> cases absentHome <;> cases lawParticular <;> cases homePersonal <;> decide

/-- §2 n.2: exceptions to exemption; no opposite duty if other scope gate fails. -/
def hostTravelExemption (traveler : Bool) (presentHost : Bool) (lawParticular : Bool) (publicOrder : Bool) (actFormalities : Bool) (immovableHere : Bool) : Bool :=
  (traveler && presentHost && lawParticular && (!(publicOrder || actFormalities || immovableHere)))

/-- Sufficient local test: fixing immovableHere = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem hostTravelExemption_blocked (traveler : Bool) (presentHost : Bool) (lawParticular : Bool) (publicOrder : Bool) (actFormalities : Bool) :
    hostTravelExemption traveler presentHost lawParticular publicOrder actFormalities true = false := by
  cases traveler <;> cases presentHost <;> cases lawParticular <;> cases publicOrder <;> cases actFormalities <;> decide

end CanonLaw.BookI.Canon13
