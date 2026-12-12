import Std

namespace CanonLaw.BookIV.Canon1009

/- Canon 1009: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3 as amended 2009: distinct mission of bishops and priests. -/
def headMissionGrade (bishop : Bool) (priest : Bool) : Bool :=
  (bishop || priest)

/- Sufficient local test: fixing priest = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem headMissionGrade_sufficient (bishop : Bool) :
    headMissionGrade bishop true = true := by
  cases bishop <;> decide

/-- p1: Classification of the three grades, not a validity decision. -/
def recognizedOrdersGrade (episcopate : Bool) (presbyterate : Bool) (diaconate : Bool) : Bool :=
  (episcopate || presbyterate || diaconate)

/- Sufficient local test: fixing diaconate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recognizedOrdersGrade_sufficient (episcopate : Bool) (presbyterate : Bool) :
    recognizedOrdersGrade episcopate presbyterate true = true := by
  cases episcopate <;> cases presbyterate <;> decide

/-- p2: Prescribed hands and consecratory prayer for the grade; not an exhaustive validity gate. -/
def ordinationRiteRequirements (impositionOfHands : Bool) (gradeSpecificPrayer : Bool) : Bool :=
  (impositionOfHands && gradeSpecificPrayer)

/- Sufficient local test: fixing gradeSpecificPrayer = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinationRiteRequirements_blocked (impositionOfHands : Bool) :
    ordinationRiteRequirements impositionOfHands false = false := by
  cases impositionOfHands <;> decide

/-- [p3] Diaconal ministry in liturgy word and charity. -/
def diaconalServiceMissionGrade (diaconate : Bool) : Bool :=
  diaconate

end CanonLaw.BookIV.Canon1009
