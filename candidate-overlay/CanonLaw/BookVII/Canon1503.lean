import Std

namespace CanonLaw.BookVII.Canon1503

/- Canon 1503: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: oral petition may be accepted, written record separately. -/
def oralPetitionGate (impededWrittenLibellus : Bool) (easyLesserCase : Bool) : Bool :=
  (impededWrittenLibellus || easyLesserCase)

/-- Sufficient local test: fixing easyLesserCase = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralPetitionGate_sufficient (impededWrittenLibellus : Bool) :
    oralPetitionGate impededWrittenLibellus true = true := by
  cases impededWrittenLibellus <;> decide

/-- p2: Written record has legal effects of written libellus. -/
def oralLibellusRecordEffect (oralPetitionAccepted : Bool) (writtenByNotary : Bool) (readToPetitioner : Bool) (approvedByPetitioner : Bool) : Bool :=
  (oralPetitionAccepted && writtenByNotary && readToPetitioner && approvedByPetitioner)

/-- Sufficient local test: fixing approvedByPetitioner = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralLibellusRecordEffect_blocked (oralPetitionAccepted : Bool) (writtenByNotary : Bool) (readToPetitioner : Bool) :
    oralLibellusRecordEffect oralPetitionAccepted writtenByNotary readToPetitioner false = false := by
  cases oralPetitionAccepted <;> cases writtenByNotary <;> cases readToPetitioner <;> decide

end CanonLaw.BookVII.Canon1503
