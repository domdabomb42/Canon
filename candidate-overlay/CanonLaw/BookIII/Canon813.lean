import Std

namespace CanonLaw.BookIII.Canon813

/- Canon 813: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Includes non-Catholic universities. -/
def universityCareDuty (diocesanBishop : Bool) (universityInTerritory : Bool) : Bool :=
  (diocesanBishop && universityInTerritory)

/-- Sufficient local test: fixing universityInTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universityCareDuty_blocked (diocesanBishop : Bool) :
    universityCareDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [main] Two expressly named forms of student pastoral provision; not exclusive of all care. -/
def studentPastoralProvisionRoute (parishEstablished : Bool) (priestStablyDesignated : Bool) : Bool :=
  (parishEstablished || priestStablyDesignated)

/-- Sufficient local test: fixing priestStablyDesignated = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem studentPastoralProvisionRoute_sufficient (parishEstablished : Bool) :
    studentPastoralProvisionRoute parishEstablished true = true := by
  cases parishEstablished <;> decide

/-- [main] Provide Catholic university centers, particularly spiritual assistance. -/
def catholicUniversityCenterDuty (diocesanBishop : Bool) (universityInTerritory : Bool) : Bool :=
  (diocesanBishop && universityInTerritory)

/-- Sufficient local test: fixing universityInTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicUniversityCenterDuty_blocked (diocesanBishop : Bool) :
    catholicUniversityCenterDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookIII.Canon813
