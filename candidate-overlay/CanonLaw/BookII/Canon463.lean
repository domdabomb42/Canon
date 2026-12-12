import Std

namespace CanonLaw.BookII.Canon463

/- Canon 463: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: observer invitation distinct from synod membership. -/
def observerInvitationGate (bishopJudgesOpportune : Bool) (otherChurchOrCommunityMember : Bool) : Bool :=
  (bishopJudgesOpportune && otherChurchOrCommunityMember)

/-- Sufficient local test: fixing otherChurchOrCommunityMember = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem observerInvitationGate_blocked (bishopJudgesOpportune : Bool) :
    observerInvitationGate bishopJudgesOpportune false = false := by
  cases bishopJudgesOpportune <;> decide

/-- [p2] Discretionary membership, distinct from observers. -/
def additionalSynodMemberInvitation (diocesanBishop : Bool) (eligibleClericConsecratedOrLay : Bool) : Bool :=
  (diocesanBishop && eligibleClericConsecratedOrLay)

/-- Sufficient local test: fixing eligibleClericConsecratedOrLay = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalSynodMemberInvitation_blocked (diocesanBishop : Bool) :
    additionalSynodMemberInvitation diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p1] Listed members must be summoned and participate, subject to c.464 impediment. -/
def mandatorySynodMemberParticipationDuty (mandatorySynodMember : Bool) (legitimateImpediment : Bool) : Bool :=
  (mandatorySynodMember && (!legitimateImpediment))

/-- Sufficient local test: fixing legitimateImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mandatorySynodMemberParticipationDuty_blocked (mandatorySynodMember : Bool) :
    mandatorySynodMemberParticipationDuty mandatorySynodMember true = false := by
  cases mandatorySynodMember <;> decide

/-- [p1i1] Required synod members. -/
def synodAuxiliaryCoadjutorSummonsDuty (coadjutorOrAuxiliary : Bool) : Bool :=
  coadjutorOrAuxiliary

/-- [p1i2] Required synod members. -/
def synodVicarsSummonsDuty (vicarGeneral : Bool) (episcopalVicar : Bool) (judicialVicar : Bool) : Bool :=
  (vicarGeneral || episcopalVicar || judicialVicar)

/-- Sufficient local test: fixing judicialVicar = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodVicarsSummonsDuty_sufficient (vicarGeneral : Bool) (episcopalVicar : Bool) :
    synodVicarsSummonsDuty vicarGeneral episcopalVicar true = true := by
  cases vicarGeneral <;> cases episcopalVicar <;> decide

/-- [p1i3] Required synod members. -/
def synodCathedralCanonsSummonsDuty (cathedralCanon : Bool) : Bool :=
  cathedralCanon

/-- [p1i4] Required synod members. -/
def synodPresbyteralCouncilSummonsDuty (presbyteralCouncilMember : Bool) : Bool :=
  presbyteralCouncilMember

/-- [p1i5] Selection by council or bishop-defined process when no council; number and mode set by bishop. -/
def synodLaySelectionRoute (layFaithful : Bool) (pastoralCouncilExists : Bool) (councilSelection : Bool) (bishopAlternativeSelection : Bool) : Bool :=
  (layFaithful && ((pastoralCouncilExists && councilSelection) || ((!pastoralCouncilExists) && bishopAlternativeSelection)))

/-- Sufficient local test: fixing layFaithful = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodLaySelectionRoute_blocked (pastoralCouncilExists : Bool) (councilSelection : Bool) (bishopAlternativeSelection : Bool) :
    synodLaySelectionRoute false pastoralCouncilExists councilSelection bishopAlternativeSelection = false := by
  cases pastoralCouncilExists <;> cases councilSelection <;> cases bishopAlternativeSelection <;> decide

/-- Sufficient local test: fixing layFaithful = true, councilSelection = true, bishopAlternativeSelection = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodLaySelectionRoute_sufficient (pastoralCouncilExists : Bool) :
    synodLaySelectionRoute true pastoralCouncilExists true true = true := by
  cases pastoralCouncilExists <;> decide

/-- [p1i6] Required synod member. -/
def synodMajorSeminaryRectorSummonsDuty (diocesanMajorSeminaryRector : Bool) : Bool :=
  diocesanMajorSeminaryRector

/-- [p1i7] Required synod members. -/
def synodVicarsForaneSummonsDuty (vicarForane : Bool) : Bool :=
  vicarForane

/-- [p1i8] At least one priest and substitute for each deanery selected by those exercising pastoral care there. -/
def synodDeaneryPriestSelectionGate (selectedPriests : Nat) (substituteSelected : Bool) (electoratePastoralCareInDeanery : Bool) : Bool :=
  ((decide (selectedPriests ≥ 1)) && substituteSelected && electoratePastoralCareInDeanery)

/-- [p1i9] Some superiors selected in number and manner set by bishop. -/
def synodInstituteSuperiorSelectionGate (instituteOrSocietySuperior : Bool) (houseInDiocese : Bool) (selectedUnderBishopNorms : Bool) : Bool :=
  (instituteOrSocietySuperior && houseInDiocese && selectedUnderBishopNorms)

/-- Sufficient local test: fixing selectedUnderBishopNorms = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodInstituteSuperiorSelectionGate_blocked (instituteOrSocietySuperior : Bool) (houseInDiocese : Bool) :
    synodInstituteSuperiorSelectionGate instituteOrSocietySuperior houseInDiocese false = false := by
  cases instituteOrSocietySuperior <;> cases houseInDiocese <;> decide

end CanonLaw.BookII.Canon463
