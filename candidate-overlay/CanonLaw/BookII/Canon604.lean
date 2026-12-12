import Std

namespace CanonLaw.BookII.Canon604

/- Canon 604: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3 amended: diocesan competence; verify edition. -/
def diocesanAssociationCompetence (diocesanBishop : Bool) (ownTerritory : Bool) (virginsAssociation : Bool) : Bool :=
  (diocesanBishop && ownTerritory && virginsAssociation)

/-- Sufficient local test: fixing virginsAssociation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanAssociationCompetence_blocked (diocesanBishop : Bool) (ownTerritory : Bool) :
    diocesanAssociationCompetence diocesanBishop ownTerritory false = false := by
  cases diocesanBishop <;> cases ownTerritory <;> decide

/-- [p1] Classification under approved rite; detailed eligibility elsewhere. -/
def virginConsecrationRoute (holyResolution : Bool) (consecratedByDiocesanBishop : Bool) (approvedLiturgicalRite : Bool) : Bool :=
  (holyResolution && consecratedByDiocesanBishop && approvedLiturgicalRite)

/-- Sufficient local test: fixing approvedLiturgicalRite = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem virginConsecrationRoute_blocked (holyResolution : Bool) (consecratedByDiocesanBishop : Bool) :
    virginConsecrationRoute holyResolution consecratedByDiocesanBishop false = false := by
  cases holyResolution <;> cases consecratedByDiocesanBishop <;> decide

/-- [p2] May associate for mutual assistance and service. -/
def virginsAssociationRight (consecratedVirgin : Bool) : Bool :=
  consecratedVirgin

/-- [p3] 2022 addition; national recognition/erection route distinct from diocesan competence. -/
def nationalAssociationCompetence (conferenceOfBishops : Bool) (ownTerritory : Bool) (nationalVirginsAssociation : Bool) : Bool :=
  (conferenceOfBishops && ownTerritory && nationalVirginsAssociation)

/-- Sufficient local test: fixing nationalVirginsAssociation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nationalAssociationCompetence_blocked (conferenceOfBishops : Bool) (ownTerritory : Bool) :
    nationalAssociationCompetence conferenceOfBishops ownTerritory false = false := by
  cases conferenceOfBishops <;> cases ownTerritory <;> decide

end CanonLaw.BookII.Canon604
