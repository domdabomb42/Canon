import Std

namespace CanonLaw.BookIII.Canon747

/- Canon 747: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann747-755_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: competence regarding human affairs limited by subject matter. -/
def moralJudgmentCompetence (churchAuthority : Bool) (fundamentalRightsOrSalvationRequires : Bool) : Bool :=
  (churchAuthority && fundamentalRightsOrSalvationRequires)

/-- Sufficient local test: fixing fundamentalRightsOrSalvationRequires = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem moralJudgmentCompetence_blocked (churchAuthority : Bool) :
    moralJudgmentCompetence churchAuthority false = false := by
  cases churchAuthority <;> decide

/-- §1: right and obligation independent of civil permission. -/
def gospelPreachingRightDuty (church : Bool) (exercisingGospelMission : Bool) : Bool :=
  (church && exercisingGospelMission)

/-- Sufficient local test: fixing exercisingGospelMission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem gospelPreachingRightDuty_blocked (church : Bool) :
    gospelPreachingRightDuty church false = false := by
  cases church <;> decide

/-- [p1] Preserve, investigate and proclaim the revealed deposit independently of human power. -/
def depositProtectionDuty (church : Bool) (teachingMission : Bool) : Bool :=
  (church && teachingMission)

/-- Sufficient local test: fixing teachingMission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem depositProtectionDuty_blocked (church : Bool) :
    depositProtectionDuty church false = false := by
  cases church <;> decide

/-- [p2] Competence to proclaim moral principles is not conditional on an individual rights dispute. -/
def moralPrinciplesCompetence (churchAuthority : Bool) (moralPrinciples : Bool) : Bool :=
  (churchAuthority && moralPrinciples)

/-- Sufficient local test: fixing moralPrinciples = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem moralPrinciplesCompetence_blocked (churchAuthority : Bool) :
    moralPrinciplesCompetence churchAuthority false = false := by
  cases churchAuthority <;> decide

end CanonLaw.BookIII.Canon747
