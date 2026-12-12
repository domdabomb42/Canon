import Std

namespace CanonLaw.BookII.Canon683

/- Canon 683: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: remedial authority. -/
def bishopRemedyGate (bishopFoundAbuse : Bool) (superiorWarnedInVain : Bool) : Bool :=
  (bishopFoundAbuse && superiorWarnedInVain)

/-- Sufficient local test: fixing superiorWarnedInVain = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopRemedyGate_blocked (bishopFoundAbuse : Bool) :
    bishopRemedyGate bishopFoundAbuse false = false := by
  cases bishopFoundAbuse <;> decide

/-- [p1] Schools exclusively for institute students excluded. -/
def bishopApostolicWorkVisitationGate (bishop : Bool) (visitationOrNecessity : Bool) (publicChurchOrSchoolOrCharitableWork : Bool) (instituteStudentsOnlySchool : Bool) : Bool :=
  (bishop && visitationOrNecessity && publicChurchOrSchoolOrCharitableWork && (!instituteStudentsOnlySchool))

/-- Sufficient local test: fixing instituteStudentsOnlySchool = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopApostolicWorkVisitationGate_blocked (bishop : Bool) (visitationOrNecessity : Bool) (publicChurchOrSchoolOrCharitableWork : Bool) :
    bishopApostolicWorkVisitationGate bishop visitationOrNecessity publicChurchOrSchoolOrCharitableWork true = false := by
  cases bishop <;> cases visitationOrNecessity <;> cases publicChurchOrSchoolOrCharitableWork <;> decide

end CanonLaw.BookII.Canon683
