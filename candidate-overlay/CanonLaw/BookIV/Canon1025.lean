import Std

namespace CanonLaw.BookIV.Canon1025

/- Canon 1025: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §§1–2: local liceity gate, other norms separately. -/
def ordinationLiceityGate (probation : Bool) (qualities : Bool) (noIrregularityOrImpediment : Bool) (prerequisites : Bool) (documents : Bool) (investigation : Bool) (usefulForMinistry : Bool) : Bool :=
  (probation && qualities && noIrregularityOrImpediment && prerequisites && documents && investigation && usefulForMinistry)

/-- Sufficient local test: fixing usefulForMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationLiceityGate_blocked (probation : Bool) (qualities : Bool) (noIrregularityOrImpediment : Bool) (prerequisites : Bool) (documents : Bool) (investigation : Bool) :
    ordinationLiceityGate probation qualities noIrregularityOrImpediment prerequisites documents investigation false = false := by
  cases probation <;> cases qualities <;> cases noIrregularityOrImpediment <;> cases prerequisites <;> cases documents <;> cases investigation <;> decide

/-- p2: Separate necessary liceity condition in addition to §1. -/
def ministryUsefulnessGate (legitimateSuperiorJudgesUseful : Bool) : Bool :=
  legitimateSuperiorJudgesUseful

/-- p3: Bishop must be assured of attachment to receiving diocese. -/
def otherDioceseAttachmentAssuranceDuty (bishopOrdainsOwnSubject : Bool) (destinedForOtherDiocese : Bool) : Bool :=
  (bishopOrdainsOwnSubject && destinedForOtherDiocese)

/-- Sufficient local test: fixing destinedForOtherDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherDioceseAttachmentAssuranceDuty_blocked (bishopOrdainsOwnSubject : Bool) :
    otherDioceseAttachmentAssuranceDuty bishopOrdainsOwnSubject false = false := by
  cases bishopOrdainsOwnSubject <;> decide

/-- Separate §1 from §2 usefulness requirement. -/
def ordinationParagraphOneLiceityGate (probation : Bool) (superiorJudgesQualities : Bool) (noIrregularityOrImpediment : Bool) (prerequisites : Bool) (documents : Bool) (investigation : Bool) : Bool :=
  (probation && superiorJudgesQualities && noIrregularityOrImpediment && prerequisites && documents && investigation)

/-- Sufficient local test: fixing investigation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationParagraphOneLiceityGate_blocked (probation : Bool) (superiorJudgesQualities : Bool) (noIrregularityOrImpediment : Bool) (prerequisites : Bool) (documents : Bool) :
    ordinationParagraphOneLiceityGate probation superiorJudgesQualities noIrregularityOrImpediment prerequisites documents false = false := by
  cases probation <;> cases superiorJudgesQualities <;> cases noIrregularityOrImpediment <;> cases prerequisites <;> cases documents <;> decide

end CanonLaw.BookIV.Canon1025
