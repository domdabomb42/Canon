import Std

namespace CanonLaw.BookII.Canon557

/- Canon 557: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: default office linkage. -/
def seminaryChurchRector (seminaryOrClericalCollegeRector : Bool) (connectedChurch : Bool) (bishopOtherwise : Bool) : Bool :=
  (seminaryOrClericalCollegeRector && connectedChurch && (!bishopOtherwise))

/-- Sufficient local test: fixing bishopOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seminaryChurchRector_blocked (seminaryOrClericalCollegeRector : Bool) (connectedChurch : Bool) :
    seminaryChurchRector seminaryOrClericalCollegeRector connectedChurch true = false := by
  cases seminaryOrClericalCollegeRector <;> cases connectedChurch <;> decide

/-- [p1] Default free appointment; otherwise confirmation or installation. -/
def rectorAppointmentRoute (diocesanBishop : Bool) (electionOrPresentationRight : Bool) : Bool :=
  (diocesanBishop && (!electionOrPresentationRight))

/-- Sufficient local test: fixing electionOrPresentationRight = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rectorAppointmentRoute_blocked (diocesanBishop : Bool) :
    rectorAppointmentRoute diocesanBishop true = false := by
  cases diocesanBishop <;> decide

/-- [p2] Even pontifical clerical institute church. -/
def instituteRectorInstallationRoute (bishop : Bool) (rectorPresentedByCompetentSuperior : Bool) : Bool :=
  (bishop && rectorPresentedByCompetentSuperior)

/-- Sufficient local test: fixing rectorPresentedByCompetentSuperior = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteRectorInstallationRoute_blocked (bishop : Bool) :
    instituteRectorInstallationRoute bishop false = false := by
  cases bishop <;> decide

end CanonLaw.BookII.Canon557
