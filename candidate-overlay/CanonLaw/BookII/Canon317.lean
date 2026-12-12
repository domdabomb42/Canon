import Std

namespace CanonLaw.BookII.Canon317

/- Canon 317: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: political party leaders excluded as moderators of these public associations. -/
def politicalModeratorBar (publicAssociation : Bool) (directlyApostolic : Bool) (politicalPartyLeadership : Bool) : Bool :=
  (publicAssociation && directlyApostolic && politicalPartyLeadership)

/-- Sufficient local test: fixing politicalPartyLeadership = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem politicalModeratorBar_blocked (publicAssociation : Bool) (directlyApostolic : Bool) :
    politicalModeratorBar publicAssociation directlyApostolic false = false := by
  cases publicAssociation <;> cases directlyApostolic <;> decide

/-- [p1] Confirmation, installation or appointment; not election by authority in every case. -/
def publicModeratorAppointmentDefault (competentErectingAuthority : Bool) (contraryStatute : Bool) : Bool :=
  (competentErectingAuthority && (!contraryStatute))

/-- Sufficient local test: fixing contraryStatute = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicModeratorAppointmentDefault_blocked (competentErectingAuthority : Bool) :
    publicModeratorAppointmentDefault competentErectingAuthority true = false := by
  cases competentErectingAuthority <;> decide

/-- [p1] Consultation when expedient. -/
def publicChaplainAppointmentGate (competentErectingAuthority : Bool) (hearingExpedient : Bool) (officialsHeard : Bool) : Bool :=
  (competentErectingAuthority && ((!hearingExpedient) || officialsHeard))

/-- Sufficient local test: fixing competentErectingAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicChaplainAppointmentGate_blocked (hearingExpedient : Bool) (officialsHeard : Bool) :
    publicChaplainAppointmentGate false hearingExpedient officialsHeard = false := by
  cases hearingExpedient <;> cases officialsHeard <;> decide

/-- Sufficient local test: fixing competentErectingAuthority = true, officialsHeard = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicChaplainAppointmentGate_sufficient (hearingExpedient : Bool) :
    publicChaplainAppointmentGate true hearingExpedient true = true := by
  cases hearingExpedient <;> decide

/-- [p2] Special internal appointment route; outside house default §1. -/
def ownHouseSuperiorCompetence (instituteAssociation : Bool) (inOwnHouseOrChurch : Bool) (superiorOfInstitute : Bool) (statutesObserved : Bool) : Bool :=
  (instituteAssociation && inOwnHouseOrChurch && superiorOfInstitute && statutesObserved)

/-- Sufficient local test: fixing statutesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownHouseSuperiorCompetence_blocked (instituteAssociation : Bool) (inOwnHouseOrChurch : Bool) (superiorOfInstitute : Bool) :
    ownHouseSuperiorCompetence instituteAssociation inOwnHouseOrChurch superiorOfInstitute false = false := by
  cases instituteAssociation <;> cases inOwnHouseOrChurch <;> cases superiorOfInstitute <;> decide

/-- [p3] Eligibility, not appointment. -/
def layModeratorEligibility (layPerson : Bool) (nonClericalAssociation : Bool) : Bool :=
  (layPerson && nonClericalAssociation)

/-- Sufficient local test: fixing nonClericalAssociation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layModeratorEligibility_blocked (layPerson : Bool) :
    layModeratorEligibility layPerson false = false := by
  cases layPerson <;> decide

/-- [p3] Exception in statutes. -/
def chaplainModeratorBar (chaplainOrAssistant : Bool) (contraryStatute : Bool) : Bool :=
  (chaplainOrAssistant && (!contraryStatute))

/-- Sufficient local test: fixing contraryStatute = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem chaplainModeratorBar_blocked (chaplainOrAssistant : Bool) :
    chaplainModeratorBar chaplainOrAssistant true = false := by
  cases chaplainOrAssistant <;> decide

end CanonLaw.BookII.Canon317
