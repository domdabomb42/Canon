import Std

namespace CanonLaw.BookII.Canon656

/- Canon 656: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Explicit validity gates. -/
def temporaryProfessionValidityGate (age : Nat) (validNovitiate : Bool) (freeCompetentAdmission : Bool) (councilVote : Bool) (freeExpressProfession : Bool) (legitimateReception : Bool) : Bool :=
  ((decide (age ≥ 18)) && validNovitiate && freeCompetentAdmission && councilVote && freeExpressProfession && legitimateReception)

/-- [maini1] Age minimum for validity. -/
def temporaryProfessionAgeGate (age : Nat) : Bool :=
  (decide (age ≥ 18))

/-- [maini2] Validly completed novitiate. -/
def temporaryProfessionNovitiateGate (validNovitiate : Bool) : Bool :=
  validNovitiate

/-- [maini3] Free admission by competent superior with council vote. -/
def temporaryProfessionAdmissionGate (competentSuperiorAdmission : Bool) (freeAdmission : Bool) (councilVote : Bool) : Bool :=
  (competentSuperiorAdmission && freeAdmission && councilVote)

/-- Sufficient local test: fixing councilVote = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryProfessionAdmissionGate_blocked (competentSuperiorAdmission : Bool) (freeAdmission : Bool) :
    temporaryProfessionAdmissionGate competentSuperiorAdmission freeAdmission false = false := by
  cases competentSuperiorAdmission <;> cases freeAdmission <;> decide

/-- [maini4] Express profession free from listed defects. -/
def temporaryProfessionFreeExpressionGate (expressProfession : Bool) (force : Bool) (graveFear : Bool) (fraud : Bool) : Bool :=
  (expressProfession && (!(force || graveFear || fraud)))

/-- Sufficient local test: fixing fraud = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryProfessionFreeExpressionGate_blocked (expressProfession : Bool) (force : Bool) (graveFear : Bool) :
    temporaryProfessionFreeExpressionGate expressProfession force graveFear true = false := by
  cases expressProfession <;> cases force <;> cases graveFear <;> decide

/-- [maini5] Reception by legitimate superior or delegate. -/
def temporaryProfessionReceptionGate (legitimateSuperiorOrDelegate : Bool) (reception : Bool) : Bool :=
  (legitimateSuperiorOrDelegate && reception)

/-- Sufficient local test: fixing reception = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryProfessionReceptionGate_blocked (legitimateSuperiorOrDelegate : Bool) :
    temporaryProfessionReceptionGate legitimateSuperiorOrDelegate false = false := by
  cases legitimateSuperiorOrDelegate <;> decide

end CanonLaw.BookII.Canon656
