import Std

namespace CanonLaw.BookIV.Canon877

/- Canon 877: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: record baptism promptly. -/
def recordDuty (pastorOfPlace : Bool) (baptismConferred : Bool) : Bool :=
  (pastorOfPlace && baptismConferred)

/-- Sufficient local test: fixing baptismConferred = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recordDuty_blocked (pastorOfPlace : Bool) :
    recordDuty pastorOfPlace false = false := by
  cases pastorOfPlace <;> decide

/-- p2: Record maternal name under enumerated conditions. -/
def unmarriedMotherNameEntryGate (maternityPubliclyEstablished : Bool) (motherWrittenRequest : Bool) (motherRequestBeforeTwoWitnesses : Bool) : Bool :=
  (maternityPubliclyEstablished || motherWrittenRequest || motherRequestBeforeTwoWitnesses)

/-- Sufficient local test: fixing motherRequestBeforeTwoWitnesses = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unmarriedMotherNameEntryGate_sufficient (maternityPubliclyEstablished : Bool) (motherWrittenRequest : Bool) :
    unmarriedMotherNameEntryGate maternityPubliclyEstablished motherWrittenRequest true = true := by
  cases maternityPubliclyEstablished <;> cases motherWrittenRequest <;> decide

/-- p2: Record paternal name under enumerated conditions. -/
def unmarriedFatherNameEntryGate (paternityPublicDocument : Bool) (fatherDeclarationBeforePastorAndTwoWitnesses : Bool) : Bool :=
  (paternityPublicDocument || fatherDeclarationBeforePastorAndTwoWitnesses)

/-- Sufficient local test: fixing fatherDeclarationBeforePastorAndTwoWitnesses = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unmarriedFatherNameEntryGate_sufficient (paternityPublicDocument : Bool) :
    unmarriedFatherNameEntryGate paternityPublicDocument true = true := by
  cases paternityPublicDocument <;> decide

/-- p3: Record adoptive parents; natural parent entry subject to civil practice and conference norms. -/
def adoptiveParentEntryDuty (adoptedChild : Bool) : Bool :=
  adoptedChild

/-- p3: Record natural parents according to paragraphs 1–2 and conference norms. -/
def adoptedNaturalParentEntryDuty (adoptedChild : Bool) (regionalCivilRecordPractice : Bool) : Bool :=
  (adoptedChild && regionalCivilRecordPractice)

/-- Sufficient local test: fixing regionalCivilRecordPractice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem adoptedNaturalParentEntryDuty_blocked (adoptedChild : Bool) :
    adoptedNaturalParentEntryDuty adoptedChild false = false := by
  cases adoptedChild <;> decide

/-- Record content, subject to §§2–3 for parent names. -/
def baptismEntryFieldGate (name : Bool) (minister : Bool) (parents : Bool) (sponsors : Bool) (witnessesIfAny : Bool) (placeDateBaptism : Bool) (placeDateBirth : Bool) : Bool :=
  (name && minister && parents && sponsors && witnessesIfAny && placeDateBaptism && placeDateBirth)

/-- Sufficient local test: fixing placeDateBirth = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismEntryFieldGate_blocked (name : Bool) (minister : Bool) (parents : Bool) (sponsors : Bool) (witnessesIfAny : Bool) (placeDateBaptism : Bool) :
    baptismEntryFieldGate name minister parents sponsors witnessesIfAny placeDateBaptism false = false := by
  cases name <;> cases minister <;> cases parents <;> cases sponsors <;> cases witnessesIfAny <;> cases placeDateBaptism <;> decide

end CanonLaw.BookIV.Canon877
