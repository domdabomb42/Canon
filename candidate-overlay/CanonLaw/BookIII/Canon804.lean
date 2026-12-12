import Std

namespace CanonLaw.BookIII.Canon804

/- Canon 804: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: qualifications even in non-Catholic schools. -/
def religionTeacherQualification (correctDoctrine : Bool) (christianWitness : Bool) (teachingSkill : Bool) : Bool :=
  (correctDoctrine && christianWitness && teachingSkill)

/-- Sufficient local test: fixing teachingSkill = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religionTeacherQualification_blocked (correctDoctrine : Bool) (christianWitness : Bool) :
    religionTeacherQualification correctDoctrine christianWitness false = false := by
  cases correctDoctrine <;> cases christianWitness <;> decide

/-- [p1] Catholic instruction subject to church authority even outside Catholic schools. -/
def catholicInstructionAuthority (catholicReligiousInstruction : Bool) (schoolOrMedia : Bool) : Bool :=
  (catholicReligiousInstruction && schoolOrMedia)

/-- Sufficient local test: fixing schoolOrMedia = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicInstructionAuthority_blocked (catholicReligiousInstruction : Bool) :
    catholicInstructionAuthority catholicReligiousInstruction false = false := by
  cases catholicReligiousInstruction <;> decide

/-- [p1] General norms; bishop regulates and supervises in diocese. -/
def conferenceReligiousEducationNorms (conference : Bool) : Bool :=
  conference

/-- [p1] Diocesan regulation and supervision. -/
def bishopReligiousEducationOversight (diocesanBishop : Bool) (ownDiocese : Bool) : Bool :=
  (diocesanBishop && ownDiocese)

/-- Sufficient local test: fixing ownDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopReligiousEducationOversight_blocked (diocesanBishop : Bool) :
    bishopReligiousEducationOversight diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookIII.Canon804
