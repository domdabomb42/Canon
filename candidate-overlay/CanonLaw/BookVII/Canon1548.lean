import Std

namespace CanonLaw.BookVII.Canon1548

/- Canon 1548: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2 item 1: exemption; sacramental information separately barred. -/
def professionalSecrecyResponseExemption (professionalSecrecy : Bool) (matterCovered : Bool) : Bool :=
  (professionalSecrecy && matterCovered)

/-- Sufficient local test: fixing matterCovered = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem professionalSecrecyResponseExemption_blocked (professionalSecrecy : Bool) :
    professionalSecrecyResponseExemption professionalSecrecy false = false := by
  cases professionalSecrecy <;> decide

/-- p1: Duty of truthful response where testimony is lawfully given; not an override of secrecy or incapacity. -/
def witnessTruthDuty (witness : Bool) (legitimatelyQuestioned : Bool) : Bool :=
  (witness && legitimatelyQuestioned)

/-- Sufficient local test: fixing legitimatelyQuestioned = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem witnessTruthDuty_blocked (witness : Bool) :
    witnessTruthDuty witness false = false := by
  cases witness <;> decide

/-- p2i1: Exemption from response; distinct from absolute confessional bar in 1550. -/
def ministerialOrProfessionalExemption (cleric : Bool) (sacredMinistryDisclosure : Bool) (professionalSecrecy : Bool) (matterCovered : Bool) : Bool :=
  ((cleric && sacredMinistryDisclosure) || (professionalSecrecy && matterCovered))

/-- Sufficient local test: fixing sacredMinistryDisclosure = false, matterCovered = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ministerialOrProfessionalExemption_blocked (cleric : Bool) (professionalSecrecy : Bool) :
    ministerialOrProfessionalExemption cleric false professionalSecrecy false = false := by
  cases cleric <;> cases professionalSecrecy <;> decide

/-- Sufficient local test: fixing professionalSecrecy = true, matterCovered = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ministerialOrProfessionalExemption_sufficient (cleric : Bool) (sacredMinistryDisclosure : Bool) :
    ministerialOrProfessionalExemption cleric sacredMinistryDisclosure true true = true := by
  cases cleric <;> cases sacredMinistryDisclosure <;> decide

/-- p2i2: Exemption from response, with close blood or affinity kinship adjudicated. -/
def graveHarmResponseExemption (fearIllRepute : Bool) (fearDangerousHardship : Bool) (fearOtherGraveHarm : Bool) (selfOrSpouseOrCloseKin : Bool) : Bool :=
  (selfOrSpouseOrCloseKin && (fearIllRepute || fearDangerousHardship || fearOtherGraveHarm))

/-- Sufficient local test: fixing selfOrSpouseOrCloseKin = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem graveHarmResponseExemption_blocked (fearIllRepute : Bool) (fearDangerousHardship : Bool) (fearOtherGraveHarm : Bool) :
    graveHarmResponseExemption fearIllRepute fearDangerousHardship fearOtherGraveHarm false = false := by
  cases fearIllRepute <;> cases fearDangerousHardship <;> cases fearOtherGraveHarm <;> decide

/-- Sufficient local test: fixing fearOtherGraveHarm = true, selfOrSpouseOrCloseKin = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem graveHarmResponseExemption_sufficient (fearIllRepute : Bool) (fearDangerousHardship : Bool) :
    graveHarmResponseExemption fearIllRepute fearDangerousHardship true true = true := by
  cases fearIllRepute <;> cases fearDangerousHardship <;> decide

/-- Two item grounds subject to 1550, not universal witness incapacity. -/
def respondingWitnessExemption (protectedMinistryOrProfessionalSecrecy : Bool) (specifiedGraveHarm : Bool) : Bool :=
  (protectedMinistryOrProfessionalSecrecy || specifiedGraveHarm)

/-- Sufficient local test: fixing specifiedGraveHarm = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem respondingWitnessExemption_sufficient (protectedMinistryOrProfessionalSecrecy : Bool) :
    respondingWitnessExemption protectedMinistryOrProfessionalSecrecy true = true := by
  cases protectedMinistryOrProfessionalSecrecy <;> decide

end CanonLaw.BookVII.Canon1548
