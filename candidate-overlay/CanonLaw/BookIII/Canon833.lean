import Std

namespace CanonLaw.BookIII.Canon833

/- Canon 833: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 4: personal profession before consultors. -/
def administratorProfessionDuty (diocesanAdministrator : Bool) : Bool :=
  diocesanAdministrator

/-- [main] Personal profession using formula approved by Apostolic See. -/
def professionFormDuty (listedPerson : Bool) : Bool :=
  listedPerson

/-- [maini1] Before president or delegate; president before assembly. -/
def councilParticipantProfessionDuty (specifiedCouncilOrSynod : Bool) (deliberativeVote : Bool) (consultativeVote : Bool) : Bool :=
  (specifiedCouncilOrSynod && (deliberativeVote || consultativeVote))

/-- Sufficient local test: fixing specifiedCouncilOrSynod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem councilParticipantProfessionDuty_blocked (deliberativeVote : Bool) (consultativeVote : Bool) :
    councilParticipantProfessionDuty false deliberativeVote consultativeVote = false := by
  cases deliberativeVote <;> cases consultativeVote <;> decide

/-- Sufficient local test: fixing specifiedCouncilOrSynod = true, consultativeVote = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem councilParticipantProfessionDuty_sufficient (deliberativeVote : Bool) :
    councilParticipantProfessionDuty true deliberativeVote true = true := by
  cases deliberativeVote <;> decide

/-- [maini1] President personally professes before council or synod. -/
def councilPresidentProfessionDuty (presidesSpecifiedCouncilOrSynod : Bool) : Bool :=
  presidesSpecifiedCouncilOrSynod

/-- [maini2] According to college statutes. -/
def cardinalProfessionDuty (promotedCardinal : Bool) : Bool :=
  promotedCardinal

/-- [maini3] Before delegate of Apostolic See. -/
def bishopProfessionDuty (promotedBishop : Bool) (equivalentDiocesanBishop : Bool) : Bool :=
  (promotedBishop || equivalentDiocesanBishop)

/-- Sufficient local test: fixing equivalentDiocesanBishop = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopProfessionDuty_sufficient (promotedBishop : Bool) :
    bishopProfessionDuty promotedBishop true = true := by
  cases promotedBishop <;> decide

/-- [maini5] Before diocesan bishop or delegate. -/
def vicarProfessionDuty (vicarGeneral : Bool) (episcopalVicar : Bool) (judicialVicar : Bool) : Bool :=
  (vicarGeneral || episcopalVicar || judicialVicar)

/-- Sufficient local test: fixing judicialVicar = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarProfessionDuty_sufficient (vicarGeneral : Bool) (episcopalVicar : Bool) :
    vicarProfessionDuty vicarGeneral episcopalVicar true = true := by
  cases vicarGeneral <;> cases episcopalVicar <;> decide

/-- [maini6] Before local ordinary or delegate at commencement. -/
def parishSeminaryProfessionDuty (pastor : Bool) (seminaryRector : Bool) (seminaryTheologyOrPhilosophyTeacher : Bool) (functionBegins : Bool) : Bool :=
  ((pastor || seminaryRector || seminaryTheologyOrPhilosophyTeacher) && functionBegins)

/-- Sufficient local test: fixing functionBegins = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishSeminaryProfessionDuty_blocked (pastor : Bool) (seminaryRector : Bool) (seminaryTheologyOrPhilosophyTeacher : Bool) :
    parishSeminaryProfessionDuty pastor seminaryRector seminaryTheologyOrPhilosophyTeacher false = false := by
  cases pastor <;> cases seminaryRector <;> cases seminaryTheologyOrPhilosophyTeacher <;> decide

/-- Sufficient local test: fixing seminaryTheologyOrPhilosophyTeacher = true, functionBegins = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishSeminaryProfessionDuty_sufficient (pastor : Bool) (seminaryRector : Bool) :
    parishSeminaryProfessionDuty pastor seminaryRector true true = true := by
  cases pastor <;> cases seminaryRector <;> decide

/-- [maini6] Before local ordinary or delegate. -/
def diaconateProfessionDuty (toBePromotedDeacon : Bool) : Bool :=
  toBePromotedDeacon

/-- [maini7] Before grand chancellor, or in absence local ordinary, or delegates. -/
def universityRectorProfessionDuty (ecclesiasticalOrCatholicUniversityRector : Bool) (functionBegins : Bool) : Bool :=
  (ecclesiasticalOrCatholicUniversityRector && functionBegins)

/-- Sufficient local test: fixing functionBegins = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universityRectorProfessionDuty_blocked (ecclesiasticalOrCatholicUniversityRector : Bool) :
    universityRectorProfessionDuty ecclesiasticalOrCatholicUniversityRector false = false := by
  cases ecclesiasticalOrCatholicUniversityRector <;> decide

/-- [maini7] Applies to any university; before priest rector or local ordinary or delegate. -/
def universityTeacherProfessionDuty (universityTeacher : Bool) (faithOrMoralsDiscipline : Bool) (functionBegins : Bool) : Bool :=
  (universityTeacher && faithOrMoralsDiscipline && functionBegins)

/-- Sufficient local test: fixing functionBegins = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universityTeacherProfessionDuty_blocked (universityTeacher : Bool) (faithOrMoralsDiscipline : Bool) :
    universityTeacherProfessionDuty universityTeacher faithOrMoralsDiscipline false = false := by
  cases universityTeacher <;> cases faithOrMoralsDiscipline <;> decide

/-- [maini7] Rector profession witness alternatives in listed order. -/
def rectorProfessionWitnessRoute (grandChancellorOrDelegate : Bool) (grandChancellorAbsent : Bool) (localOrdinaryOrDelegate : Bool) : Bool :=
  (grandChancellorOrDelegate || (grandChancellorAbsent && localOrdinaryOrDelegate))

/-- Sufficient local test: fixing grandChancellorOrDelegate = false, localOrdinaryOrDelegate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rectorProfessionWitnessRoute_blocked (grandChancellorAbsent : Bool) :
    rectorProfessionWitnessRoute false grandChancellorAbsent false = false := by
  cases grandChancellorAbsent <;> decide

/-- Sufficient local test: fixing grandChancellorOrDelegate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rectorProfessionWitnessRoute_sufficient (grandChancellorAbsent : Bool) (localOrdinaryOrDelegate : Bool) :
    rectorProfessionWitnessRoute true grandChancellorAbsent localOrdinaryOrDelegate = true := by
  cases grandChancellorAbsent <;> cases localOrdinaryOrDelegate <;> decide

/-- [maini7] University teacher witness alternatives. -/
def teacherProfessionWitnessRoute (priestRectorOrDelegate : Bool) (localOrdinaryOrDelegate : Bool) : Bool :=
  (priestRectorOrDelegate || localOrdinaryOrDelegate)

/-- Sufficient local test: fixing localOrdinaryOrDelegate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem teacherProfessionWitnessRoute_sufficient (priestRectorOrDelegate : Bool) :
    teacherProfessionWitnessRoute priestRectorOrDelegate true = true := by
  cases priestRectorOrDelegate <;> decide

/-- [maini8] According to constitutions. -/
def clericalInstituteSuperiorProfessionDuty (superior : Bool) (clericalReligiousInstituteOrSociety : Bool) : Bool :=
  (superior && clericalReligiousInstituteOrSociety)

/-- Sufficient local test: fixing clericalReligiousInstituteOrSociety = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericalInstituteSuperiorProfessionDuty_blocked (superior : Bool) :
    clericalInstituteSuperiorProfessionDuty superior false = false := by
  cases superior <;> decide

end CanonLaw.BookIII.Canon833
