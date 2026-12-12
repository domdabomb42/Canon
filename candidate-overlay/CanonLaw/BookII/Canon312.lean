import Std

namespace CanonLaw.BookII.Canon312

/- Canon 312: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 n.3: default diocesan erection competence, excluding administrator. -/
def diocesanErectionCompetence (diocesanBishop : Bool) (ownTerritory : Bool) (diocesanAssociation : Bool) (reservedByApostolicPrivilege : Bool) : Bool :=
  (diocesanBishop && ownTerritory && diocesanAssociation && (!reservedByApostolicPrivilege))

/-- Sufficient local test: fixing reservedByApostolicPrivilege = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanErectionCompetence_blocked (diocesanBishop : Bool) (ownTerritory : Bool) (diocesanAssociation : Bool) :
    diocesanErectionCompetence diocesanBishop ownTerritory diocesanAssociation true = false := by
  cases diocesanBishop <;> cases ownTerritory <;> cases diocesanAssociation <;> decide

/-- §2: necessary consent gate even with apostolic privilege, including specified house-consent route. -/
def bishopConsentValidityGate (writtenConsent : Bool) (validHouseConsentForProperAssociation : Bool) : Bool :=
  (writtenConsent || validHouseConsentForProperAssociation)

/-- Sufficient local test: fixing validHouseConsentForProperAssociation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopConsentValidityGate_sufficient (writtenConsent : Bool) :
    bishopConsentValidityGate writtenConsent true = true := by
  cases writtenConsent <;> decide

/-- [p1i1] Authority for universal or international association. -/
def holySeeErectionCompetence (holySee : Bool) (universalOrInternational : Bool) : Bool :=
  (holySee && universalOrInternational)

/-- Sufficient local test: fixing universalOrInternational = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem holySeeErectionCompetence_blocked (holySee : Bool) :
    holySeeErectionCompetence holySee false = false := by
  cases holySee <;> decide

/-- [p1i2] Authority for national association. -/
def conferenceErectionCompetence (conferenceOfBishops : Bool) (nationalAssociation : Bool) (ownTerritory : Bool) : Bool :=
  (conferenceOfBishops && nationalAssociation && ownTerritory)

/-- Sufficient local test: fixing ownTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceErectionCompetence_blocked (conferenceOfBishops : Bool) (nationalAssociation : Bool) :
    conferenceErectionCompetence conferenceOfBishops nationalAssociation false = false := by
  cases conferenceOfBishops <;> cases nationalAssociation <;> decide

/-- [p1i3] Administrator excluded; reservation to others not ignored. -/
def diocesanDefaultCompetence (diocesanBishop : Bool) (ownTerritory : Bool) (diocesanAssociation : Bool) (apostolicReservation : Bool) : Bool :=
  (diocesanBishop && ownTerritory && diocesanAssociation && (!apostolicReservation))

/-- Sufficient local test: fixing apostolicReservation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanDefaultCompetence_blocked (diocesanBishop : Bool) (ownTerritory : Bool) (diocesanAssociation : Bool) :
    diocesanDefaultCompetence diocesanBishop ownTerritory diocesanAssociation true = false := by
  cases diocesanBishop <;> cases ownTerritory <;> cases diocesanAssociation <;> decide

/-- [p2] Specific substitute for association erection consent. -/
def houseConsentEquivalent (bishopHouseErectionConsent : Bool) (sameHouseOrAttachedChurch : Bool) (properToInstitute : Bool) : Bool :=
  (bishopHouseErectionConsent && sameHouseOrAttachedChurch && properToInstitute)

/-- Sufficient local test: fixing properToInstitute = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem houseConsentEquivalent_blocked (bishopHouseErectionConsent : Bool) (sameHouseOrAttachedChurch : Bool) :
    houseConsentEquivalent bishopHouseErectionConsent sameHouseOrAttachedChurch false = false := by
  cases bishopHouseErectionConsent <;> cases sameHouseOrAttachedChurch <;> decide

end CanonLaw.BookII.Canon312
