import Std

namespace CanonLaw.BookII.Canon443

/- Canon 443: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: cap on optional presbyters and other faithful. -/
def additionalConsultativeNumberGate (additional : Nat) (priorCategories : Nat) : Bool :=
  (decide ((2 * additional) ≤ priorCategories))

/-- [p1i1] Mandatory invitation and deliberative vote. -/
def diocesanCouncilDeliberativeVote (diocesanBishop : Bool) (withinCouncilTerritory : Bool) : Bool :=
  (diocesanBishop && withinCouncilTerritory)

/-- Sufficient local test: fixing withinCouncilTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanCouncilDeliberativeVote_blocked (diocesanBishop : Bool) :
    diocesanCouncilDeliberativeVote diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p1i2] Mandatory invitation and deliberative vote. -/
def coadjutorAuxiliaryCouncilVote (coadjutorOrAuxiliary : Bool) (withinCouncilTerritory : Bool) : Bool :=
  (coadjutorOrAuxiliary && withinCouncilTerritory)

/-- Sufficient local test: fixing withinCouncilTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem coadjutorAuxiliaryCouncilVote_blocked (coadjutorOrAuxiliary : Bool) :
    coadjutorAuxiliaryCouncilVote coadjutorOrAuxiliary false = false := by
  cases coadjutorOrAuxiliary <;> decide

/-- [p1i3] Mandatory invitation and deliberative vote for special function. -/
def specialTitularCouncilVote (titularBishop : Bool) (specialFunctionEntrusted : Bool) (withinCouncilTerritory : Bool) : Bool :=
  (titularBishop && specialFunctionEntrusted && withinCouncilTerritory)

/-- Sufficient local test: fixing withinCouncilTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialTitularCouncilVote_blocked (titularBishop : Bool) (specialFunctionEntrusted : Bool) :
    specialTitularCouncilVote titularBishop specialFunctionEntrusted false = false := by
  cases titularBishop <;> cases specialFunctionEntrusted <;> decide

/-- [p2] Optional invitation, deliberative vote if called. -/
def residentTitularCouncilVote (titularBishop : Bool) (residesInTerritory : Bool) (called : Bool) : Bool :=
  (titularBishop && residesInTerritory && called)

/-- Sufficient local test: fixing called = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residentTitularCouncilVote_blocked (titularBishop : Bool) (residesInTerritory : Bool) :
    residentTitularCouncilVote titularBishop residesInTerritory false = false := by
  cases titularBishop <;> cases residesInTerritory <;> decide

/-- [p3i1] Mandatory invitation with consultative vote only. -/
def vicarCouncilConsultativeVote (vicarGeneralOrEpiscopal : Bool) (withinTerritory : Bool) : Bool :=
  (vicarGeneralOrEpiscopal && withinTerritory)

/-- Sufficient local test: fixing withinTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarCouncilConsultativeVote_blocked (vicarGeneralOrEpiscopal : Bool) :
    vicarCouncilConsultativeVote vicarGeneralOrEpiscopal false = false := by
  cases vicarGeneralOrEpiscopal <;> decide

/-- [p3i2] Mandatory category; number fixed under law. -/
def majorSuperiorCouncilConsultativeVote (majorSuperior : Bool) (electedByPeers : Bool) (quotaObserved : Bool) : Bool :=
  (majorSuperior && electedByPeers && quotaObserved)

/-- Sufficient local test: fixing quotaObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem majorSuperiorCouncilConsultativeVote_blocked (majorSuperior : Bool) (electedByPeers : Bool) :
    majorSuperiorCouncilConsultativeVote majorSuperior electedByPeers false = false := by
  cases majorSuperior <;> cases electedByPeers <;> decide

/-- [p3i3] Mandatory consultative category. -/
def academicCouncilConsultativeVote (qualifyingRectorOrDean : Bool) (institutionWithinTerritory : Bool) : Bool :=
  (qualifyingRectorOrDean && institutionWithinTerritory)

/-- Sufficient local test: fixing institutionWithinTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem academicCouncilConsultativeVote_blocked (qualifyingRectorOrDean : Bool) :
    academicCouncilConsultativeVote qualifyingRectorOrDean false = false := by
  cases qualifyingRectorOrDean <;> decide

/-- [p3i4] Elected rectors, quota under law. -/
def seminaryRectorCouncilConsultativeVote (majorSeminaryRector : Bool) (electedByRectors : Bool) (quotaObserved : Bool) : Bool :=
  (majorSeminaryRector && electedByRectors && quotaObserved)

/-- Sufficient local test: fixing quotaObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seminaryRectorCouncilConsultativeVote_blocked (majorSeminaryRector : Bool) (electedByRectors : Bool) :
    seminaryRectorCouncilConsultativeVote majorSeminaryRector electedByRectors false = false := by
  cases majorSeminaryRector <;> cases electedByRectors <;> decide

/-- [p5] Two members per listed body, consultative only. -/
def provincialDelegatesGate (provincialCouncil : Bool) (qualifyingChapterOrCouncil : Bool) (twoMembersCollegiallySelected : Bool) : Bool :=
  (provincialCouncil && qualifyingChapterOrCouncil && twoMembersCollegiallySelected)

/-- Sufficient local test: fixing twoMembersCollegiallySelected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provincialDelegatesGate_blocked (provincialCouncil : Bool) (qualifyingChapterOrCouncil : Bool) :
    provincialDelegatesGate provincialCouncil qualifyingChapterOrCouncil false = false := by
  cases provincialCouncil <;> cases qualifyingChapterOrCouncil <;> decide

/-- [p6] Guests not necessarily voting members. -/
def councilGuestInvitationGate (competentCouncilAuthority : Bool) (expedient : Bool) : Bool :=
  (competentCouncilAuthority && expedient)

/-- Sufficient local test: fixing expedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem councilGuestInvitationGate_blocked (competentCouncilAuthority : Bool) :
    councilGuestInvitationGate competentCouncilAuthority false = false := by
  cases competentCouncilAuthority <;> decide

/-- [p1] Listed bishops summoned with deliberative vote; scope supplied. -/
def particularCouncilDeliberativeSummonsDuty (diocesanBishop : Bool) (coadjutorOrAuxiliary : Bool) (entrustedTitularBishop : Bool) : Bool :=
  (diocesanBishop || coadjutorOrAuxiliary || entrustedTitularBishop)

/-- Sufficient local test: fixing entrustedTitularBishop = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularCouncilDeliberativeSummonsDuty_sufficient (diocesanBishop : Bool) (coadjutorOrAuxiliary : Bool) :
    particularCouncilDeliberativeSummonsDuty diocesanBishop coadjutorOrAuxiliary true = true := by
  cases diocesanBishop <;> cases coadjutorOrAuxiliary <;> decide

/-- [p3] Listed non-deliberative participants must be summoned. -/
def particularCouncilConsultativeSummonsDuty (qualifyingVicar : Bool) (selectedMajorSuperior : Bool) (qualifiedAcademicOfficer : Bool) (selectedSeminaryRector : Bool) : Bool :=
  (qualifyingVicar || selectedMajorSuperior || qualifiedAcademicOfficer || selectedSeminaryRector)

/-- Sufficient local test: fixing selectedSeminaryRector = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularCouncilConsultativeSummonsDuty_sufficient (qualifyingVicar : Bool) (selectedMajorSuperior : Bool) (qualifiedAcademicOfficer : Bool) :
    particularCouncilConsultativeSummonsDuty qualifyingVicar selectedMajorSuperior qualifiedAcademicOfficer true = true := by
  cases qualifyingVicar <;> cases selectedMajorSuperior <;> cases qualifiedAcademicOfficer <;> decide

end CanonLaw.BookII.Canon443
